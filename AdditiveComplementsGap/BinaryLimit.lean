import AdditiveComplementsGap.ZhangGap
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Step 1: Spectral Rigidity of Weak Limits (`exact_endpoint_asymptotics`)

This module proves that for any infinite almost perfect additive complements
`A, B ⊆ ℕ` with `0 ∈ A ∩ B` and `upperRatio A B < 8 / 5`, every sufficiently large
minimal-excess level `N` (`A(N) B(N) - N = L`) satisfies (up to swapping `A` and `B`):
  `|maxBelow A N / N - 2 / 3| < ε` and `|maxBelow B N / N - 1 / 3| < ε`.

Our proof is completely self-contained and avoids Prokhorov's theorem, Radon–Nikodym
derivatives, tempered distributions, and `AddCircle` Fourier spaces:
1. **Helly's diagonal selection** on `ℚ` extracts right-continuous limit CDFs `F, G`
   on `[0, 1]` wrapped as `StieltjesFunction` measures `μ, ν`.
2. **Fubini integration by parts** gives `μ̂(ξ) = c e^{-2π i ξ b} + 2π i ξ ∫_a^b e^{-2π i ξ y} F(y) dy`,
   yielding `μ̂(ξ) ν̂(ξ) = ∫_0^1 e^{-2π i ξ t} dt` via Dominated Convergence.
3. **Self-contained Fejér-kernel Fourier uniqueness** on `[0, 1]` / `[-1/2, 1/2]` gives
   measure symmetry (`μ̃ = μ̃_rev`, `ν̃ = ν̃_rev`) and `1/d`-periodicity `F(x + 1/d) = F(x) + 1/d`.
4. **Pure-measure binary splitting for `r_ν ∈ (1/4, 3/8)`:**
   - `ν̃̂(1) ≠ 0` (`cos(2πx) > 0` on `(-1/4, 1/4)`),
   - `ν̃̂(2) = 0 ∨ ν̃̂(3) = 0` via the explicit trigonometric barrier
     `(cos(2πx) + 1/√2)(cos(2πx) - 1/√2)² = (1/4)cos(6πx) - (1/(2√2))cos(4πx) + (1/4)cos(2πx) ≥ 0`
     on `(-3/8, 3/8)`,
   - `ν̃̂(3) = 0` (with `ν̃̂(2) ≠ 0`) is killed by pure measure-sum comparison `lam1 + lam2 = L_{[-1/2, 1/2]}`
     and `κ ≥ (2/3)/(2/3 - r_ν) > 8/5`,
   - `ν̃̂(2) = 0` forces `F(x + 1/2) = F(x) + 1/2` and rescales `(F, G) ↦ (F₁, G₁)` with
     `r_{G₁} = 1 - 2 r_ν ∈ (1/4, 3/8)`.
   Iterating `r_{k+1} = 1 - 2 r_k` forces `2^k |r_ν - 1/3| ≤ 1/8` for all `k`, hence `r_ν = 1/3`!
-/

open scoped BigOperators
open Filter Set MeasureTheory Complex Real

namespace AdditiveComplementsGap

noncomputable section

/-! ### Part 0: Elementary Interval-Integral Helpers -/

private lemma not_countable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hcnt
  have h0 : volume (Set.Ioo a b) = 0 := hcnt.measure_zero volume
  rw [Real.volume_Ioo] at h0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0

private lemma intervalIntegrable_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hmeas : AEStronglyMeasurable f volume)
    (C : ℝ) (hbdd : ∀ᵐ x ∂(volume.restrict (Set.uIoc a b)), ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hmeas.restrict C hbdd

private lemma intervalIntegrable_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const (c := (0 : E)))
  | @insert i s hi ih =>
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) = (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert hi
    rw [hrew]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma integral_finset_sum' {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) = (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert hi
    rw [hrew, Finset.sum_insert hi,
        intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
          (intervalIntegrable_finset_sum s (fun j hj => h j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

private lemma integral_exp_mul_eq {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Complex.exp (c * (t : ℂ)) =
      (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    exact (hlin.cexp.div_const c).congr_deriv (by rw [mul_div_cancel_right₀ _ hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ)))).intervalIntegrable a b),
      sub_div]

/-! ### Part 1: Helly's Diagonal Selection Theorem on `[0, 1]` -/

/-- Monotone right-continuous limit from rational pointwise limits on `ℚ`. -/
def hellyRightLim (f₀ : ℚ → ℝ) (x : ℝ) : ℝ :=
  sInf (f₀ '' {q : ℚ | x < (q : ℝ)})

lemma hellyRightLim_properties {f₀ : ℚ → ℝ}
    (hmono : Monotone f₀)
    (h0 : ∀ q : ℚ, (q : ℝ) < 0 → f₀ q = 0)
    (h1 : ∀ q : ℚ, (1 : ℝ) ≤ (q : ℝ) → f₀ q = 1)
    (hbdd : ∀ q : ℚ, 0 ≤ f₀ q ∧ f₀ q ≤ 1) :
    let F := hellyRightLim f₀
    Monotone F ∧
    (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
    (∀ x < 0, F x = 0) ∧
    (∀ x ≥ 1, F x = 1) ∧
    (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
    (∀ (x : ℝ) (q : ℚ), (q : ℝ) < x → f₀ q ≤ F x) ∧
    (∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → F x ≤ f₀ q) := by
  intro F
  have hne : ∀ x : ℝ, (f₀ '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨f₀ q, q, hq, rfl⟩
  have hlb : ∀ x : ℝ, BddBelow (f₀ '' {q : ℚ | x < (q : ℝ)}) := by
    intro x; refine ⟨0, ?_⟩; rintro _ ⟨q, _, rfl⟩; exact (hbdd q).1
  have hle_q : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → F x ≤ f₀ q := by
    intro x q hq
    exact csInf_le (hlb x) ⟨q, hq, rfl⟩
  have hge_q : ∀ (x : ℝ) (q : ℚ), (q : ℝ) < x → f₀ q ≤ F x := by
    intro x q hq
    refine le_csInf (hne x) ?_
    rintro _ ⟨q', hq', rfl⟩
    exact hmono (Rat.cast_le.mp (le_of_lt (lt_trans hq hq')))
  have hF_mono : Monotone F := by
    intro x y hxy
    refine le_csInf (hne y) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hle_q x q (lt_of_le_of_lt hxy hq)
  have hF_bdd : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by
    intro x
    constructor
    · refine le_csInf (hne x) ?_; rintro _ ⟨q, _, rfl⟩; exact (hbdd q).1
    · obtain ⟨q, hq⟩ := exists_rat_gt x
      exact le_trans (hle_q x q hq) (hbdd q).2
  have hF_neg : ∀ x < 0, F x = 0 := by
    intro x hx
    apply le_antisymm _ (hF_bdd x).1
    obtain ⟨q, hxq, hq0⟩ := exists_rat_btwn hx
    exact le_trans (hle_q x q hxq) (le_of_eq (h0 q hq0))
  have hF_ge1 : ∀ x ≥ 1, F x = 1 := by
    intro x hx
    apply le_antisymm (hF_bdd x).2
    refine le_csInf (hne x) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact le_of_eq (h1 q (le_of_lt (lt_of_le_of_lt hx hq))).symm
  have hF_rc : ∀ x, ContinuousWithinAt F (Set.Ici x) x := by
    intro x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- By definition of sInf, there exists q > x with f₀ q < F x + ε
    have hlt : F x < F x + ε := by linarith
    obtain ⟨y, ⟨q, hxq, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (hne x) hlt
    have hxq' : x < (q : ℝ) := hxq
    refine ⟨(q : ℝ) - x, by linarith, fun t ht hdist => ?_⟩
    have hxt : x ≤ t := ht
    have htq : t < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
      linarith
    have h1' : F x ≤ F t := hF_mono hxt
    have h2' : F t ≤ f₀ q := hle_q t q htq
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨hF_mono, hF_bdd, hF_neg, hF_ge1, hF_rc, hge_q, hle_q⟩

/-- Wrap a Helly right-continuous CDF into a Mathlib `StieltjesFunction`. -/
def mkProbStieltjes (F : ℝ → ℝ) (hmono : Monotone F)
    (hrc : ∀ x, ContinuousWithinAt F (Set.Ici x) x) : StieltjesFunction ℝ where
  toFun := F
  mono' := hmono
  right_continuous' := hrc

/-- **Helly's Diagonal Extraction:** Given sequences of monotone CDFs `F_j, G_j : ℝ → ℝ`
supported on `[0, 1]` and a sequence `α_j ∈ [0, 1]`, extract a strictly increasing
subsequence `ψ` and right-continuous CDFs `F, G` + limit `α ∈ [0, 1]` such that
`F_(ψ n) x → F x` at every continuity point of `F`, `G_(ψ n) x → G x` at every
continuity point of `G`, and `α_(ψ n) → α`. -/
theorem helly_diagonal_extraction
    (Fj Gj : ℕ → ℝ → ℝ) (αj : ℕ → ℝ)
    (hFm : ∀ j, Monotone (Fj j)) (hGm : ∀ j, Monotone (Gj j))
    (hF0 : ∀ j, ∀ x < 0, Fj j x = 0) (hF1 : ∀ j, ∀ x ≥ 1, Fj j x = 1)
    (hG0 : ∀ j, ∀ x < 0, Gj j x = 0) (hG1 : ∀ j, ∀ x ≥ 1, Gj j x = 1)
    (hFb : ∀ j x, 0 ≤ Fj j x ∧ Fj j x ≤ 1) (hGb : ∀ j x, 0 ≤ Gj j x ∧ Gj j x ≤ 1)
    (hαb : ∀ j, 0 ≤ αj j ∧ αj j ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (F G : StieltjesFunction ℝ) (α : ℝ),
      StrictMono ψ ∧
      0 ≤ α ∧ α ≤ 1 ∧
      Tendsto (fun n => αj (ψ n)) atTop (nhds α) ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧ (∀ x < 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1) ∧
      (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧ (∀ x < 0, G x = 0) ∧ (∀ x ≥ 1, G x = 1) ∧
      (∀ x, ContinuousAt F x → Tendsto (fun n => Fj (ψ n) x) atTop (nhds (F x))) ∧
      (∀ x, ContinuousAt G x → Tendsto (fun n => Gj (ψ n) x) atTop (nhds (G x))) := by
  -- Enumerate ℚ via surjection e : ℕ → ℚ
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  -- Extract step 0: subsequence φ₀ along which αj converges
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨α, hα_mem, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    hcomp.tendsto_subseq (fun j => hαb j)
  -- Recursive step: given a strictly increasing subsequence σ, refine it so both Fj (σ ·) (e n) and Gj (σ ·) (e n) converge
  have hstep : ∀ (n : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        (∃ a ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => Fj (σ (τ k)) (e n)) atTop (nhds a)) ∧
        (∃ b ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => Gj (σ (τ k)) (e n)) atTop (nhds b)) := by
    intro n σ _
    obtain ⟨a, ha, τ₁, hτ₁_mono, hτ₁_lim⟩ := hcomp.tendsto_subseq (fun k => hFb (σ k) (e n))
    obtain ⟨b, hb, τ₂, hτ₂_mono, hτ₂_lim⟩ := hcomp.tendsto_subseq (fun k => hGb (σ (τ₁ k)) (e n))
    exact ⟨τ₁ ∘ τ₂, hτ₁_mono.comp hτ₂_mono,
      ⟨a, ha, hτ₁_lim.comp hτ₂_mono.tendsto_atTop⟩, ⟨b, hb, hτ₂_lim⟩⟩
  -- Build nested chain of subsequences φ : ℕ → (ℕ → ℕ) via Nat.rec
  let build : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨φ₀, hφ₀_mono⟩ (fun n prev =>
      let τ := Classical.choose (hstep n prev.1 prev.2)
      ⟨prev.1 ∘ τ, prev.2.comp (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩)
  have hbuild_spec : ∀ n,
      (∃ a ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => Fj ((build (n + 1)).1 k) (e n)) atTop (nhds a)) ∧
      (∃ b ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => Gj ((build (n + 1)).1 k) (e n)) atTop (nhds b)) := by
    intro n
    exact (Classical.choose_spec (hstep n (build n).1 (build n).2)).2
  -- Show that for m ≤ n, build n is a subsequence of build m (i.e. ∃ ρ, StrictMono ρ ∧ (build n).1 = (build m).1 ∘ ρ)
  have hsubseq : ∀ m n, m ≤ n → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (build n).1 = (build m).1 ∘ ρ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k hmk ih =>
      obtain ⟨ρ, hρm, hρeq⟩ := ih
      let τ := Classical.choose (hstep k (build k).1 (build k).2)
      have hτm : StrictMono τ := (Classical.choose_spec (hstep k (build k).1 (build k).2)).1
      refine ⟨ρ ∘ τ, hρm.comp hτm, ?_⟩
      change (build k).1 ∘ τ = (build m).1 ∘ (ρ ∘ τ)
      rw [hρeq]; rfl
  -- Diagonal subsequence ψ n := (build n).1 n
  let ψ : ℕ → ℕ := fun n => (build n).1 n
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let τ := Classical.choose (hstep n (build n).1 (build n).2)
    have hτm : StrictMono τ := (Classical.choose_spec (hstep n (build n).1 (build n).2)).1
    have hle : n + 1 ≤ τ (n + 1) := hτm.id_le (n + 1)
    change (build n).1 n < (build n).1 (τ (n + 1))
    exact (build n).2 (by omega)
  -- Helper: if u ∘ (build m).1 tends to L, then u ∘ ψ tends to L!
  have hdiag_lim : ∀ {m : ℕ} {u : ℕ → ℝ} {L : ℝ},
      Tendsto (fun k => u ((build m).1 k)) atTop (nhds L) →
      Tendsto (fun n => u (ψ n)) atTop (nhds L) := by
    intro m u L hlim
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hlim ε hε
    refine ⟨max m K, fun n hn => ?_⟩
    obtain ⟨ρ, hρm, hρeq⟩ := hsubseq m n (le_trans (le_max_left _ _) hn)
    have hψn : ψ n = (build m).1 (ρ n) := congrFun hρeq n
    rw [hψn]
    exact hK (ρ n) (le_trans (le_trans (le_max_right _ _) hn) (hρm.id_le n))
  -- αj (ψ n) → α
  have hα_lim : Tendsto (fun n => αj (ψ n)) atTop (nhds α) := hdiag_lim (m := 0) hφ₀_lim
  -- Pointwise limits on ℚ
  have hq_lim : ∀ q : ℚ,
      (∃ a ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => Fj (ψ n) (q : ℝ)) atTop (nhds a)) ∧
      (∃ b ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => Gj (ψ n) (q : ℝ)) atTop (nhds b)) := by
    intro q
    obtain ⟨n, rfl⟩ := he_surj q
    obtain ⟨⟨a, ha, hFa⟩, ⟨b, hb, hGb⟩⟩ := hbuild_spec n
    exact ⟨⟨a, ha, hdiag_lim (m := n + 1) (u := fun j => Fj j (e n)) hFa⟩,
           ⟨b, hb, hdiag_lim (m := n + 1) (u := fun j => Gj j (e n)) hGb⟩⟩
  let F₀ : ℚ → ℝ := fun q => Classical.choose (hq_lim q).1
  let G₀ : ℚ → ℝ := fun q => Classical.choose (hq_lim q).2
  have hF₀_lim : ∀ q : ℚ, Tendsto (fun n => Fj (ψ n) (q : ℝ)) atTop (nhds (F₀ q)) :=
    fun q => (Classical.choose_spec (hq_lim q).1).2
  have hG₀_lim : ∀ q : ℚ, Tendsto (fun n => Gj (ψ n) (q : ℝ)) atTop (nhds (G₀ q)) :=
    fun q => (Classical.choose_spec (hq_lim q).2).2
  have hF₀_mono : Monotone F₀ := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hF₀_lim q₁) (hF₀_lim q₂)
      (Eventually.of_forall fun n => hFm (ψ n) (by exact_mod_cast hq))
  have hG₀_mono : Monotone G₀ := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hG₀_lim q₁) (hG₀_lim q₂)
      (Eventually.of_forall fun n => hGm (ψ n) (by exact_mod_cast hq))
  have hF₀_0 : ∀ q : ℚ, (q : ℝ) < 0 → F₀ q = 0 := fun q hq =>
    tendsto_nhds_unique (hF₀_lim q) (by simpa [hF0 _ _ hq] using tendsto_const_nhds)
  have hF₀_1 : ∀ q : ℚ, (1 : ℝ) ≤ (q : ℝ) → F₀ q = 1 := fun q hq =>
    tendsto_nhds_unique (hF₀_lim q) (by simpa [hF1 _ _ hq] using tendsto_const_nhds)
  have hG₀_0 : ∀ q : ℚ, (q : ℝ) < 0 → G₀ q = 0 := fun q hq =>
    tendsto_nhds_unique (hG₀_lim q) (by simpa [hG0 _ _ hq] using tendsto_const_nhds)
  have hG₀_1 : ∀ q : ℚ, (1 : ℝ) ≤ (q : ℝ) → G₀ q = 1 := fun q hq =>
    tendsto_nhds_unique (hG₀_lim q) (by simpa [hG1 _ _ hq] using tendsto_const_nhds)
  have hF₀_b : ∀ q : ℚ, 0 ≤ F₀ q ∧ F₀ q ≤ 1 := fun q => (Classical.choose_spec (hq_lim q).1).1
  have hG₀_b : ∀ q : ℚ, 0 ≤ G₀ q ∧ G₀ q ≤ 1 := fun q => (Classical.choose_spec (hq_lim q).2).1
  have hFp := hellyRightLim_properties hF₀_mono hF₀_0 hF₀_1 hF₀_b
  have hGp := hellyRightLim_properties hG₀_mono hG₀_0 hG₀_1 hG₀_b
  let F := mkProbStieltjes (hellyRightLim F₀) hFp.1 hFp.2.2.2.2.1
  let G := mkProbStieltjes (hellyRightLim G₀) hGp.1 hGp.2.2.2.2.1
  -- Convergence at continuity points
  have hconv_cont : ∀ (Hj : ℕ → ℝ → ℝ) (H₀ : ℚ → ℝ) (H : StieltjesFunction ℝ),
      (∀ j, Monotone (Hj j)) →
      (∀ q : ℚ, Tendsto (fun n => Hj (ψ n) (q : ℝ)) atTop (nhds (H₀ q))) →
      (∀ (x : ℝ) (q : ℚ), (q : ℝ) < x → H₀ q ≤ H x) →
      (∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → H x ≤ H₀ q) →
      ∀ x, ContinuousAt H x → Tendsto (fun n => Hj (ψ n) x) atTop (nhds (H x)) := by
    intro Hj H₀ H hHm hH₀_lim hge hle x hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hclose⟩ := hcont (ε / 2) (by linarith)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x < x + δ by linarith)
    -- Also take q₁' ∈ (x - δ, q₁) and q₂' ∈ (q₂, x + δ) so H(q₁') ≤ H₀(q₁) ≤ H(x) ≤ H₀(q₂) ≤ H(q₂')!
    obtain ⟨q₁', hq₁'_lo, hq₁'_hi⟩ := exists_rat_btwn hq₁_lo
    obtain ⟨q₂', hq₂'_lo, hq₂'_hi⟩ := exists_rat_btwn hq₂_hi
    have hH_q1' : H x - ε / 2 < H (q₁' : ℝ) := by
      have := hclose (show dist (q₁' : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hH_q2' : H (q₂' : ℝ) < H x + ε / 2 := by
      have := hclose (show dist (q₂' : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hH₀_lo : H x - ε / 2 < H₀ q₁ := lt_of_lt_of_le hH_q1' (hle (q₁' : ℝ) q₁ hq₁'_hi)
    have hH₀_hi : H₀ q₂ < H x + ε / 2 := lt_of_le_of_lt (hge (q₂' : ℝ) q₂ hq₂'_lo) hH_q2'
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hH₀_lim q₁)) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hH₀_lim q₂)) (ε / 4) (by linarith)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hlo : Hj (ψ n) (q₁ : ℝ) ≤ Hj (ψ n) x := hHm (ψ n) (le_of_lt hq₁_hi)
    have hhi : Hj (ψ n) x ≤ Hj (ψ n) (q₂ : ℝ) := hHm (ψ n) (le_of_lt hq₂_lo)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨ψ, F, G, α, hψ_mono, hα_mem.1, hα_mem.2, hα_lim,
    hFp.2.1, hFp.2.2.1, hFp.2.2.2.1,
    hGp.2.1, hGp.2.2.1, hGp.2.2.2.1,
    hconv_cont Fj F₀ F hFm hF₀_lim hFp.2.2.2.2.2.1 hFp.2.2.2.2.2.2,
    hconv_cont Gj G₀ G hGm hG₀_lim hGp.2.2.2.2.2.1 hGp.2.2.2.2.2.2⟩

/-! ### Part 2: Stieltjes Measure Support & Fubini Integration by Parts -/

/-- Support and total mass of a compactly supported `StieltjesFunction`. -/
lemma stieltjes_measure_support {F : StieltjesFunction ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (h0 : ∀ x < a, F x = 0) (h1 : ∀ x ≥ b, F x = c) :
    F.measure (Set.Iio a) = 0 ∧
    F.measure (Set.Ioi b) = 0 ∧
    F.measure Set.univ = ENNReal.ofReal c ∧
    ∀ y ∈ Set.Icc a b, F.measure (Set.Icc a y) = ENNReal.ofReal (F y) := by
  have hIio : F.measure (Set.Iio a) = 0 := by
    have hunion : Set.Iio a = ⋃ n : ℕ, Set.Ioc (a - (n + 1 : ℕ)) (a - 1 / ((n : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (max (a - x) (1 / (a - x)))
        refine ⟨n, ?_, ?_⟩
        · have : a - x < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
          push_cast; linarith
        · have h1' : 1 / (a - x) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
          have hax : 0 < a - x := by linarith
          have hn1 : 0 < (n : ℝ) + 1 := by positivity
          have : 1 / ((n : ℝ) + 1) < a - x := by
            rw [div_lt_iff₀ hn1]
            have := (div_lt_iff₀ hax).mp h1'
            nlinarith
          linarith
      · rintro ⟨n, _, hhi⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion, measure_iUnion_null_iff]
    intro n
    rw [StieltjesFunction.measure_Ioc,
        h0 (a - 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
        h0 (a - ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith), sub_self, ENNReal.ofReal_zero]
  have hIoi : F.measure (Set.Ioi b) = 0 := by
    have hunion : Set.Ioi b = ⋃ n : ℕ, Set.Ioc b (b + (n + 1 : ℕ)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (x - b)
        exact ⟨n, hx, by push_cast; linarith⟩
      · rintro ⟨n, hlo, _⟩; exact hlo
    rw [hunion, measure_iUnion_null_iff]
    intro n
    rw [StieltjesFunction.measure_Ioc, h1 _ (by push_cast; linarith), h1 b (le_refl b),
        sub_self, ENNReal.ofReal_zero]
  have hIcc_y : ∀ y ∈ Set.Icc a b, F.measure (Set.Icc a y) = ENNReal.ofReal (F y) := by
    intro y hy
    have hsplit : Set.Ioc (a - 1) y = Set.Ioo (a - 1) a ∪ Set.Icc a y := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro ⟨h1', h2'⟩; rcases lt_or_ge x a with h | h
        · exact Or.inl ⟨h1', h⟩
        · exact Or.inr ⟨h, h2'⟩
      · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · exact ⟨h1', le_trans (le_of_lt h2') hy.1⟩
        · exact ⟨by linarith, h2'⟩
    have hnull : F.measure (Set.Ioo (a - 1) a) = 0 :=
      measure_mono_null (fun x hx => hx.2) hIio
    have hdisj : Disjoint (Set.Ioo (a - 1) a) (Set.Icc a y) := by
      rw [Set.disjoint_left]; intro x h1' h2'; linarith [h1'.2, h2'.1]
    have hm := StieltjesFunction.measure_Ioc F (a - 1) y
    rw [hsplit, measure_union hdisj measurableSet_Icc, hnull, zero_add] at hm
    rw [hm, h0 (a - 1) (by linarith), sub_zero]
  have huniv : F.measure Set.univ = ENNReal.ofReal c := by
    have hpart : (Set.univ : Set ℝ) = Set.Iio a ∪ Set.Icc a b ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
      rcases lt_or_ge x a with h | h
      · exact Or.inl (Or.inl h)
      · rcases le_or_gt x b with h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr h'
    rw [hpart]
    have hd1 : Disjoint (Set.Iio a) (Set.Icc a b) := by
      rw [Set.disjoint_left]; intro x h1' h2'; linarith [Set.mem_Iio.mp h1', (Set.mem_Icc.mp h2').1]
    have hd2 : Disjoint (Set.Iio a ∪ Set.Icc a b) (Set.Ioi b) := by
      rw [Set.disjoint_left]; intro x h1' h2'
      rcases h1' with h | h
      · linarith [Set.mem_Iio.mp h, Set.mem_Ioi.mp h2']
      · linarith [(Set.mem_Icc.mp h).2, Set.mem_Ioi.mp h2']
    rw [measure_union hd2 measurableSet_Ioi, measure_union hd1 measurableSet_Icc,
        hIio, hIoi, zero_add, add_zero, hIcc_y b ⟨le_of_lt hab, le_refl b⟩, h1 b (le_refl b)]
  exact ⟨hIio, hIoi, huniv, hIcc_y⟩

/-- Fourier transform of a finite Borel measure on `ℝ`. -/
def fourierM (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) ∂μ

/-- **Fubini Integration by Parts for Stieltjes Fourier Transform:**
For any `F : StieltjesFunction ℝ` supported on `[a, b]` with total mass `c ≥ 0`:
`fourierM F.measure ξ = c * exp(-2π i ξ b) + (2π i ξ) * ∫ y in a..b, exp(-2π i ξ y) * F y`. -/
theorem fourierM_stieltjes_ibp {F : StieltjesFunction ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (h0 : ∀ x < a, F x = 0) (h1 : ∀ x ≥ b, F x = c) (ξ : ℝ) :
    fourierM F.measure ξ =
      (c : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (b : ℂ))) +
      (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ∫ y in a..b, Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (F y : ℂ) := by
  obtain ⟨hIio, hIoi, huniv, hIcc_y⟩ := stieltjes_measure_support hab hc h0 h1
  haveI : IsFiniteMeasure F.measure := ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have hcomp_null : F.measure (Set.Icc a b)ᶜ = 0 := by
    have : (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
    rw [this, measure_union_null hIio hIoi]
  -- Handle ξ = 0 directly
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [fourierM, Measure.real_def, huniv, ENNReal.toReal_ofReal hc]
  -- For ξ ≠ 0, apply Fubini to f(x, y) = 1_{x ≤ y} * (-2π i ξ) * exp(-2π i ξ y) on [a, b] × [a, b]
  let g : ℝ → ℂ := fun y => -(2 * Real.pi * Complex.I * (ξ : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)))
  let Φ : ℝ × ℝ → ℂ := fun p => if p.1 ≤ p.2 then g p.2 else 0
  have hμ_eq : F.measure.restrict (Set.Icc a b) = F.measure :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcomp_null)
  -- Integrability of Φ on F.measure.prod (volume.restrict (Icc a b))
  have hΦ_meas : AEStronglyMeasurable Φ (F.measure.prod (volume.restrict (Set.Icc a b))) := by
    have hg_cont : Continuous g := by fun_prop
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd |>.measurableSet
    exact (hg_cont.comp continuous_snd).aestronglyMeasurable.indicator hmeas_set |>.congr
      (Eventually.of_forall fun p => by simp [Φ, Set.indicator])
  have hΦ_int : Integrable Φ (F.measure.prod (volume.restrict (Set.Icc a b))) := by
    refine Integrable.of_bound hΦ_meas (2 * Real.pi * |ξ|) (Eventually.of_forall fun p => ?_)
    dsimp [Φ, g]
    split_ifs
    · rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos),
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
      have hexp1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (p.2 : ℂ)))‖ = 1 := by
        have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (p.2 : ℂ)) =
            ((-(2 * Real.pi * ξ * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    · simp; positivity
  have hfub := MeasureTheory.integral_integral_swap (f := fun x y => Φ (x, y)) hΦ_int
  -- Evaluate LHS of Fubini: ∫ x ∂F.measure, ∫ y in Icc a b, Φ (x, y)
  have hLHS : ∫ x, (∫ y, Φ (x, y) ∂volume.restrict (Set.Icc a b)) ∂F.measure =
      (c : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (b : ℂ))) - fourierM F.measure ξ := by
    have hinner : ∀ x ∈ Set.Icc a b,
        ∫ y, Φ (x, y) ∂volume.restrict (Set.Icc a b) =
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (b : ℂ))) -
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
      intro x hx
      -- Restrict to Icc x b
      have hset : ∫ y, Φ (x, y) ∂volume.restrict (Set.Icc a b) = ∫ y in x..b, g y := by
        rw [intervalIntegral.integral_of_le hx.2, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        have h1 : ∫ y in Set.Icc a b, Φ (x, y) = ∫ y in Set.Icc a b, Set.indicator (Set.Ici x) g y := by
          refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
          simp [Φ, Set.indicator]
        rw [h1, setIntegral_indicator measurableSet_Ici]
        have hinter : Set.Icc a b ∩ Set.Ici x = Set.Icc x b := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1', h2'⟩ => ⟨⟨le_trans hx.1 h1', h2'⟩, h1'⟩⟩
        rw [hinter]
      rw [hset]
      -- FTC for y ↦ exp(-2π i ξ y)
      have hderiv : ∀ y ∈ Set.uIcc x b,
          HasDerivAt (fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) (g y) y := by
        intro y _
        have hlin : HasDerivAt (fun t : ℝ => -(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
            (-(2 * Real.pi * Complex.I * (ξ : ℂ))) y := by
          have := (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-(2 * Real.pi * Complex.I * (ξ : ℂ)))
          simpa [mul_one, neg_mul] using this
        simpa [g, mul_comm] using hlin.cexp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous g).intervalIntegrable x b)
    rw [← hμ_eq]
    rw [setIntegral_congr_fun measurableSet_Icc hinner]
    rw [hμ_eq, integral_sub (integrable_const _) (by
      have hc_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) := by fun_prop
      exact Integrable.of_bound hc_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
            ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]))]
    simp [fourierM, Measure.real_def, huniv, ENNReal.toReal_ofReal hc, Complex.real_smul]
  -- Evaluate RHS of Fubini: ∫ y in Icc a b, (∫ x ∂F.measure, Φ (x, y))
  have hRHS : ∫ y, (∫ x, Φ (x, y) ∂F.measure) ∂volume.restrict (Set.Icc a b) =
      -(2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ∫ y in a..b, Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (F y : ℂ) := by
    have hinner : ∀ y ∈ Set.Icc a b, ∫ x, Φ (x, y) ∂F.measure = g y * (F y : ℂ) := by
      intro y hy
      rw [← hμ_eq]
      have h1 : ∫ x in Set.Icc a b, Φ (x, y) ∂F.measure =
          ∫ x in Set.Icc a b, Set.indicator (Set.Iic y) (fun _ => g y) x ∂F.measure := by
        refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
        simp [Φ, Set.indicator]
      rw [h1, setIntegral_indicator measurableSet_Iic]
      have hinter : Set.Icc a b ∩ Set.Iic y = Set.Icc a y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1', _⟩, h3'⟩ => ⟨h1', h3'⟩, fun ⟨h1', h2'⟩ => ⟨⟨h1', le_trans h2' hy.2⟩, h2'⟩⟩
      rw [hinter, setIntegral_const, Measure.real_def, hIcc_y y hy, ENNReal.toReal_ofReal (by
        have hmono := F.mono
        have := h0 (a - 1) (by linarith)
        have := hmono (show a - 1 ≤ y by linarith [hy.1])
        linarith), Complex.real_smul, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Icc hinner,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hab)]
    dsimp [g]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hLHS, hRHS] at hfub
  linear_combination -hfub

/-! ### Part 3: Self-Contained Fejér-Kernel Fourier Uniqueness -/

/-- Fejér kernel `K_N(t) = (1/N) * ‖∑_{j < N} exp(2π i j t)‖^2`. -/
def fejerK (N : ℕ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ 2

lemma fejerK_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerK N t := by
  unfold fejerK; positivity

lemma fejerK_eq_trig_sum {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (fejerK N t : ℂ) =
      (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
  unfold fejerK
  push_cast
  congr 1
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]; ring

lemma integral_exp_int_eq_zero {k : ℤ} (hk : k ≠ 0) (a : ℝ) :
    ∫ t in a..(a + 1), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    have h1 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have h2 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero h1 Complex.I_ne_zero) h2
  rw [show (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
        (fun t : ℝ => Complex.exp (c * (t : ℂ))) from rfl,
      integral_exp_mul_eq hc_ne a (a + 1)]
  have hper : Complex.exp (c * ((a + 1 : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
    have hrew : c * ((a + 1 : ℝ) : ℂ) = c * (a : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; ring
    rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self, zero_div]

lemma integral_fejerK_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t = 1 := by
  have hcast : ((∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [fejerK_eq_trig_sum hN]
    rw [intervalIntegral.integral_const_mul, integral_finset_sum']
    · have hinner : ∀ j ∈ Finset.range N,
          ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ l ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) = 1 := by
        intro j hj
        rw [integral_finset_sum']
        · rw [Finset.sum_eq_single j]
          · simp; norm_num
          · intro l _ hne
            have hk : (j : ℤ) - (l : ℤ) ≠ 0 := by omega
            have h1 := integral_exp_int_eq_zero hk (-1 / 2)
            have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
            rwa [h2] at h1
          · intro hnot; exact absurd hj hnot
        · intro l _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  exact_mod_cast hcast

lemma fejerK_le_outside {N : ℕ} (hN : 1 ≤ N) {δ t : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ |t|) (ht : |t| ≤ 1 / 2) :
    fejerK N t ≤ 1 / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
  unfold fejerK
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hgeom : (ω - 1) * ∑ j ∈ Finset.range N, ω ^ j = ω ^ N - 1 := by
    simpa [mul_comm] using mul_geom_sum ω N
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) = ω ^ j := by
    intro j; dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  -- ‖ω - 1‖ = 2 * |sin(π t)| ≥ 2 * sin(π δ) > 0
  have hω1 : ‖ω - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have hfac : ω - 1 = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
        (Complex.exp (Real.pi * Complex.I * (t : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) := by
      dsimp [ω]; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; ring
    have hsin : Complex.exp (Real.pi * Complex.I * (t : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
        2 * Complex.I * Complex.sin ((Real.pi * t : ℝ) : ℂ) := by
      rw [Complex.sin]; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    rw [hfac, hsin, norm_mul, norm_mul, norm_mul]
    have hnorm1 : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      have hrew : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hsin_ge : Real.sin (Real.pi * δ) ≤ |Real.sin (Real.pi * t)| := by
    have habs_sin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_or_gt 0 t with h0 | h0
      · have ht_le : t ≤ 1 / 2 := (abs_le.mp ht).2
        rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
      · have ht_ge : -(1 / 2) ≤ t := (abs_le.mp ht).1
        rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_of_nonpos (by
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (-t)) (by nlinarith [Real.pi_pos])
          rw [mul_neg, Real.sin_neg] at hnn; linarith)]
    rw [habs_sin]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hω_lb : 2 * Real.sin (Real.pi * δ) ≤ ‖ω - 1‖ := by linarith
  have hω_ne : ‖ω - 1‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hω_lb)
  have hnum_le : ‖ω ^ N - 1‖ ≤ 2 := by
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]; have hrew : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    calc ‖ω ^ N - 1‖ ≤ ‖ω ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hω_norm, one_pow, norm_one]; norm_num
  have hsum_le : ‖∑ j ∈ Finset.range N, ω ^ j‖ ≤ 1 / Real.sin (Real.pi * δ) := by
    have h1 : ‖ω - 1‖ * ‖∑ j ∈ Finset.range N, ω ^ j‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum_le
    rw [le_div_iff₀ hsin_pos]
    nlinarith [norm_nonneg (∑ j ∈ Finset.range N, ω ^ j)]
  have hsq_le : ‖∑ j ∈ Finset.range N, ω ^ j‖ ^ 2 ≤ 1 / (Real.sin (Real.pi * δ)) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    simpa [div_pow, one_pow] using this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, ω ^ j‖ ^ 2
      ≤ (1 / (N : ℝ)) * (1 / (Real.sin (Real.pi * δ)) ^ 2) := by gcongr
    _ = 1 / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by ring

/-- **Self-Contained Fejér-Kernel Fourier Uniqueness:**
If `w : ℝ → ℝ` is `1`-periodic, bounded, measurable, and has all integer Fourier
coefficients equal to `0`, then `w y = 0` at every continuity point `y` of `w`. -/
theorem fejer_uniqueness {w : ℝ → ℝ} (hper : Function.Periodic w 1)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, |w x| ≤ M)
    (hmeas : Measurable w)
    (hfourier : ∀ k : ℤ, ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) = 0) :
    ∀ y, ContinuousAt w y → w y = 0 := by
  intro y hcont
  -- First, for every N ≥ 1, ∫ t in (-1/2)..(1/2), fejerK N t * w (y - t) = 0!
  have hint_zero : ∀ N ≥ 1, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * w (y - t) = 0 := by
    intro N hN
    suffices hC : ((∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * w (y - t) : ℝ) : ℂ) = 0 by
      exact_mod_cast hC
    rw [← intervalIntegral.integral_ofReal]
    have hrew : ∀ t : ℝ, ((fejerK N t * w (y - t) : ℝ) : ℂ) =
        (1 / (N : ℂ)) * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) * (w (y - t) : ℂ) := by
      intro t
      rw [Complex.ofReal_mul, fejerK_eq_trig_sum hN t, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_finset_sum']
    · suffices hall : ∀ j ∈ Finset.range N,
          ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ∑ l ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) * (w (y - t) : ℂ) = 0 by
        rw [Finset.sum_congr rfl hall, Finset.sum_const_zero, mul_zero]
      intro j _
      rw [integral_finset_sum']
      · refine Finset.sum_eq_zero fun l _ => ?_
        set k : ℤ := (j : ℤ) - (l : ℤ)
        -- Substitute x = y - t: ∫_{-1/2}^{1/2} exp(2π i k t) w(y - t) dt = exp(2π i k y) * ∫_{y-1/2}^{y+1/2} exp(-2π i k x) w(x) dx
        have hsub : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * (w (y - t) : ℂ) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
            ∫ x in (y - 1 / 2 : ℝ)..(y + 1 / 2 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ))) y
              (a := -1 / 2) (b := 1 / 2)
          have heq_bounds : y - (1 / 2 : ℝ) = y - 1 / 2 ∧ y - (-1 / 2 : ℝ) = y + 1 / 2 := ⟨rfl, by ring⟩
          rw [heq_bounds.1, heq_bounds.2] at hcomp
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hsub]
        -- By 1-periodicity of x ↦ exp(-2π i k x) * w(x), ∫_{y-1/2}^{y+1/2} = ∫_{-1/2}^{1/2} = 0!
        have hper_f : Function.Periodic (fun x : ℝ =>
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ)) 1 := by
          intro x
          have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ))) =
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
            have h1 : -(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
                -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          dsimp only; rw [hexp, hper x]
        have hper_int := hper_f.intervalIntegral_add_eq (y - 1 / 2) (-1 / 2)
        have hb1 : y - 1 / 2 + 1 = y + 1 / 2 := by ring
        have hb2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
        rw [hb1, hb2] at hper_int
        rw [hper_int, hfourier k, mul_zero]
      · intro l _
        have hmeas_t : Measurable (fun t : ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) * (w (y - t) : ℂ)) :=
          (by fun_prop : Measurable _).mul (Complex.continuous_ofReal.measurable.comp (hmeas.comp (measurable_const.sub measurable_id)))
        refine intervalIntegrable_of_bound hmeas_t.aestronglyMeasurable M (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
          have hrew : 2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ) =
              ((2 * Real.pi * (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [h1, one_mul]; exact hbdd _
    · intro j _
      refine intervalIntegrable_finset_sum _ fun l _ => ?_
      have hmeas_t : Measurable (fun t : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ)) * (w (y - t) : ℂ)) :=
        (by fun_prop : Measurable _).mul (Complex.continuous_ofReal.measurable.comp (hmeas.comp (measurable_const.sub measurable_id)))
      refine intervalIntegrable_of_bound hmeas_t.aestronglyMeasurable M (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (t : ℂ) =
            ((2 * Real.pi * (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]; exact hbdd _
  -- Now show |w y| ≤ ε for every ε > 0!
  suffices h0 : |w y| ≤ 0 by exact abs_le.mp h0 |> fun h => by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₀, hδ₀, hclose⟩ := hcont (ε / 2) (by linarith)
  let δ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  -- Choose N ≥ 1 large enough that (2 * M) / (N * sin(π δ)^2) ≤ ε / 2
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((4 * (M + 1)) / (ε * (Real.sin (Real.pi * δ)) ^ 2)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast le_of_lt this
  have hK_cont : Continuous (fejerK N) := by unfold fejerK; fun_prop
  have hmeas_wy : Measurable (fun t : ℝ => w (y - t)) := hmeas.comp (measurable_const.sub measurable_id)
  have hint_prod : IntervalIntegrable (fun t => fejerK N t * (w y - w (y - t))) volume (-1 / 2) (1 / 2) := by
    have hK_bdd : ∃ C, ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), |fejerK N t| ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont.continuousOn
      exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
    obtain ⟨C, hC⟩ := hK_bdd
    refine intervalIntegrable_of_bound
      ((hK_cont.measurable.mul (measurable_const.sub hmeas_wy)).aestronglyMeasurable)
      (max 0 C * (2 * M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hC t ⟨le_of_lt ht.1, ht.2⟩
    have h2 : |w y - w (y - t)| ≤ 2 * M := by
      calc |w y - w (y - t)| ≤ |w y| + |w (y - t)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
        _ = 2 * M := by ring
    exact mul_le_mul (le_trans h1 (le_max_right _ _)) h2 (abs_nonneg _) (by positivity)
  have hwy_eq : w y = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * (w y - w (y - t)) := by
    have hsub : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * (w y - w (y - t)) =
        (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * w y) -
        (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * w (y - t)) := by
      simp_rw [mul_sub]
      apply intervalIntegral.integral_sub
      · exact (hK_cont.mul continuous_const).intervalIntegrable _ _
      · have : (fun t => fejerK N t * w (y - t)) = (fun t => fejerK N t * w y - fejerK N t * (w y - w (y - t))) := by
          ext t; ring
        rw [this]
        exact (hK_cont.mul continuous_const).intervalIntegrable _ _ |>.sub hint_prod
    rw [hsub, hint_zero N hN1, sub_zero, intervalIntegral.integral_mul_const, integral_fejerK_eq_one hN1, one_mul]
  rw [hwy_eq]
  -- Pointwise bound: |fejerK N t * (w y - w (y - t))| ≤ (ε / 2) * fejerK N t + (2 * M) / (N * sin(π δ)^2)
  have hpt : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      |fejerK N t * (w y - w (y - t))| ≤
        (ε / 2) * fejerK N t + (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (fejerK_nonneg N t)]
    by_cases htd : |t| < δ
    · have hdist : dist (y - t) y < δ₀ := by
        rw [Real.dist_eq, show y - t - y = -t by ring, abs_neg]
        exact lt_of_lt_of_le htd (by dsimp [δ]; linarith [min_le_left (δ₀ / 2) (1 / 4)])
      have hdiff := hclose hdist
      rw [Real.dist_eq, abs_sub_comm] at hdiff
      have h1 : fejerK N t * |w y - w (y - t)| ≤ (ε / 2) * fejerK N t := by
        nlinarith [fejerK_nonneg N t]
      have h2 : 0 ≤ (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by positivity
      linarith
    · push_neg at htd
      have hK_le := fejerK_le_outside hN1 hδ_pos htd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hdiff : |w y - w (y - t)| ≤ 2 * M := by
        calc |w y - w (y - t)| ≤ |w y| + |w (y - t)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbdd _) (hbdd _)
          _ = 2 * M := by ring
      have h1 : fejerK N t * |w y - w (y - t)| ≤ (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
        calc fejerK N t * |w y - w (y - t)|
            ≤ (1 / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2)) * (2 * M) :=
              mul_le_mul hK_le hdiff (abs_nonneg _) (by positivity)
          _ = (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by ring
      have h2 : 0 ≤ (ε / 2) * fejerK N t := mul_nonneg (by positivity) (fejerK_nonneg N t)
      linarith
  have hnorm_le : |∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerK N t * (w y - w (y - t))| ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |fejerK N t * (w y - w (y - t))| :=
    intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have hmono_int : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |fejerK N t * (w y - w (y - t))| ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((ε / 2) * fejerK N t + (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2)) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_prod.abs
    · exact ((continuous_const.mul hK_cont).add continuous_const).intervalIntegrable _ _
    · exact hpt
  have hrhs_eval : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((ε / 2) * fejerK N t + (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2)) =
      ε / 2 + (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
    rw [intervalIntegral.integral_add ((hK_cont.intervalIntegrable _ _).const_mul (ε / 2))
        (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_fejerK_eq_one hN1, mul_one,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htail_le : (2 * M) / ((N : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) ≤ ε / 2 := by
    have h1 : (4 * (M + 1)) / (ε * (Real.sin (Real.pi * δ)) ^ 2) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [hnorm_le, hmono_int, hrhs_eval, htail_le]

/-! ### Part 4: Corollaries of Fejér Uniqueness (Symmetry & `1/d`-Periodicity) -/

/-- Helper: Extend a function on `[-1/2, 1/2)` to a `1`-periodic function on `ℝ`. -/
def periodizeHalf (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - ⌊x + 1 / 2⌋)

lemma periodizeHalf_periodic (f : ℝ → ℝ) : Function.Periodic (periodizeHalf f) 1 := by
  intro x; unfold periodizeHalf
  have : x + 1 + 1 / 2 = (x + 1 / 2) + 1 := by ring
  rw [this, Int.floor_add_one]
  congr 1; push_cast; ring

lemma periodizeHalf_eq_on {f : ℝ → ℝ} {x : ℝ} (hlo : -1 / 2 ≤ x) (hhi : x < 1 / 2) :
    periodizeHalf f x = f x := by
  unfold periodizeHalf
  have hfl : ⌊x + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

/-- Helper: Extend a function on `[0, 1)` to a `1`-periodic function on `ℝ`. -/
def periodizeUnit (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - ⌊x⌋)

lemma periodizeUnit_periodic (f : ℝ → ℝ) : Function.Periodic (periodizeUnit f) 1 := by
  intro x; unfold periodizeUnit
  rw [Int.floor_add_one]; congr 1; push_cast; ring

lemma periodizeUnit_eq_on {f : ℝ → ℝ} {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 1) :
    periodizeUnit f x = f x := by
  unfold periodizeUnit
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hlo, hhi⟩
  rw [hfl]; simp

set_option maxHeartbeats 400000 in
/-- **Corollary 1:** Any probability `StieltjesFunction` `H` supported on `[-1/2, 1/2]`
with `fourierM H.measure k = 0` for all `k ∈ ℤ \ {0}` satisfies `H x = x + 1/2` on `[-1/2, 1/2]`. -/
lemma stieltjes_eq_lebesgue_of_fourier_zero {H : StieltjesFunction ℝ}
    (h0 : ∀ x < -1 / 2, H x = 0) (h1 : ∀ x ≥ 1 / 2, H x = 1)
    (hf : ∀ k : ℤ, k ≠ 0 → fourierM H.measure k = 0) :
    ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), H x = x + 1 / 2 := by
  have hH_bdd : ∀ x, 0 ≤ H x ∧ H x ≤ 1 := fun x =>
    ⟨by have := H.mono (show min x (-1) ≤ x from min_le_left _ _); rw [h0 (min x (-1)) (by linarith [min_le_right x (-1)])] at this; exact this,
     by have := H.mono (show x ≤ max x 1 from le_max_left _ _); rw [h1 (max x 1) (by linarith [le_max_right x 1])] at this; exact this⟩
  let c₀ : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (H x - (x + 1 / 2))
  let w : ℝ → ℝ := periodizeHalf (fun x => H x - (x + 1 / 2) - c₀)
  -- Check Fourier coefficients of w vanish for ALL k : ℤ!
  have hw_fourier : ∀ k : ℤ, ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) = 0 := by
    intro k
    have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((H x - (x + 1 / 2) - c₀ : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_pt : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne_pt] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hmem
      dsimp only [w]
      rw [periodizeHalf_eq_on (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hx)]
    rw [hcongr]
    rcases eq_or_ne k 0 with rfl | hk
    · -- k = 0: ∫ (H x - (x + 1/2) - c₀) = c₀ - c₀ = 0!
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      rw [intervalIntegral.integral_ofReal]
      have hH_int : IntervalIntegrable (fun x => H x - (x + 1 / 2)) volume (-1 / 2) (1 / 2) :=
        (H.mono.intervalIntegrable).sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [intervalIntegral.integral_sub hH_int (continuous_const.intervalIntegrable _ _)]
      simp [c₀]; ring
    · -- k ≠ 0: apply fourierM_stieltjes_ibp to BOTH H and L_{[-1/2, 1/2]}!
      have hibp_H := fourierM_stieltjes_ibp (F := H) (a := -1 / 2) (b := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) h0 h1 (k : ℝ)
      rw [hf k hk] at hibp_H
      -- Compute ∫_{-1/2}^{1/2} exp(-2π i k x) * (x + 1/2) dx via FTC!
      have hibp_L : (0 : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ))) +
          (2 * Real.pi * Complex.I * (k : ℂ)) *
            ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((x + 1 / 2 : ℝ) : ℂ) := by
        let α : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
        have hα_ne : α ≠ 0 := by
          dsimp [α]
          have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk))
        have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) * ((t + 1 / 2 : ℝ) : ℂ) / α -
                Complex.exp (α * (t : ℂ)) / α ^ 2)
              (Complex.exp (α * (x : ℂ)) * ((x + 1 / 2 : ℝ) : ℂ)) x := by
          intro x _
          have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
          have hexp := hlin.cexp
          have htx : HasDerivAt (fun t : ℝ => ((t + 1 / 2 : ℝ) : ℂ)) 1 x := by
            have := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((1 / 2 : ℝ) : ℂ)
            simpa using this
          have hprod := hexp.mul htx
          have h1' := hprod.div_const α
          have h2' := hexp.div_const (α ^ 2)
          exact (h1'.sub h2').congr_deriv (by field_simp [hα_ne]; ring)
        have hint_val := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        have hper_e : Complex.exp (α * ((-1 / 2 : ℝ) : ℂ)) = Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) := by
          have hrew : α * ((-1 / 2 : ℝ) : ℂ) = α * ((1 / 2 : ℝ) : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
            dsimp [α]; push_cast; ring
          rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have heval : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (α * (x : ℂ)) * ((x + 1 / 2 : ℝ) : ℂ) =
            Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) / α := by
          rw [hint_val, hper_e]; push_cast; ring
        have heq_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((x + 1 / 2 : ℝ) : ℂ) =
            Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) / α := by
          simpa [α, neg_mul] using heval
        rw [heq_int]
        dsimp [α]; field_simp [hα_ne]; ring
      have hcoeff_ne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hH_sub_L : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((H x - (x + 1 / 2) : ℝ) : ℂ) = 0 := by
        have hdiff : (2 * Real.pi * Complex.I * (k : ℂ)) *
            ((∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (H x : ℂ)) -
             (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((x + 1 / 2 : ℝ) : ℂ))) = 0 := by
          simp only [Complex.ofReal_one, Complex.ofReal_intCast, one_mul] at hibp_H
          linear_combination hibp_H.symm - hibp_L.symm
        have hzero := (mul_eq_zero.mp hdiff).resolve_left hcoeff_ne
        have hH_int' : IntervalIntegrable (fun x => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (H x : ℂ)) volume (-1 / 2) (1 / 2) := by
          refine intervalIntegrable_of_bound
            ((by fun_prop : Continuous _).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp H.mono.measurable).aestronglyMeasurable)
            1 (Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1' : ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
            have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]
          rw [h1', one_mul, abs_of_nonneg (hH_bdd x).1]; exact (hH_bdd x).2
        rw [← intervalIntegral.integral_sub hH_int' ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hzero
        simpa [mul_sub] using hzero
      have hc0_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (c₀ : ℂ) = 0 := by
        rw [intervalIntegral.integral_mul_const]
        have h1' := integral_exp_int_eq_zero (k := -k) (neg_ne_zero.mpr hk) (-1 / 2)
        have h2' : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
        rw [h2'] at h1'
        have h3' : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = 0 := by
          simpa [neg_mul, mul_neg] using h1'
        rw [h3', zero_mul]
      have hH_sub_int : IntervalIntegrable (fun x =>
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((H x - (x + 1 / 2) : ℝ) : ℂ)) volume (-1 / 2) (1 / 2) := by
        have hmeas_s : Measurable (fun x => H x - (x + 1 / 2)) := H.mono.measurable.sub (by fun_prop)
        refine intervalIntegrable_of_bound
          ((by fun_prop : Continuous _).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp hmeas_s).aestronglyMeasurable)
          3 ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1' : ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
          have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [h1', one_mul, abs_le]
        have := hH_bdd x; constructor <;> linarith [hx.1, hx.2]
      have hsplit_sub : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((H x - (x + 1 / 2) - c₀ : ℝ) : ℂ) =
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((H x - (x + 1 / 2) : ℝ) : ℂ)) -
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (c₀ : ℂ)) := by
        rw [← intervalIntegral.integral_sub hH_sub_int ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun x _ => ?_; push_cast; ring
      rw [hsplit_sub, hH_sub_L, hc0_int, sub_self]
  -- Apply Fejér uniqueness: w vanishes at every continuity point of H in (-1/2, 1/2)!
  have hw_meas : Measurable w := by
    unfold w periodizeHalf
    have hfl : Measurable (fun x : ℝ => x - (⌊x + 1 / 2⌋ : ℝ)) :=
      measurable_id.sub ((measurable_from_top : Measurable ((↑) : ℤ → ℝ)).comp (Int.measurable_floor.comp (measurable_id.add measurable_const)))
    exact ((H.mono.measurable.sub (measurable_id.add measurable_const)).sub measurable_const).comp hfl
  have hw_bdd : ∀ x, |w x| ≤ 3 + |c₀| := by
    intro x; unfold w periodizeHalf
    have hfl1 := Int.floor_le (x + 1 / 2)
    have hfl2 := Int.lt_floor_add_one (x + 1 / 2)
    have ht : -1 / 2 ≤ x - (⌊x + 1 / 2⌋ : ℝ) ∧ x - (⌊x + 1 / 2⌋ : ℝ) < 1 / 2 := ⟨by linarith, by linarith⟩
    have hb := hH_bdd (x - (⌊x + 1 / 2⌋ : ℝ))
    rw [abs_le]; constructor <;> linarith [neg_abs_le c₀, le_abs_self c₀]
  have hw_zero_cont : ∀ y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), ContinuousAt H y →
      H y - (y + 1 / 2) - c₀ = 0 := by
    intro y hy hcont
    have hw_cont : ContinuousAt w y := by
      have hev : w =ᶠ[nhds y] (fun x => H x - (x + 1 / 2) - c₀) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
        exact periodizeHalf_eq_on (le_of_lt hx.1) hx.2
      exact ((hcont.sub (continuousAt_id.add continuousAt_const)).sub continuousAt_const).congr hev.symm
    have h0' := fejer_uniqueness (periodizeHalf_periodic _) (by positivity) hw_bdd hw_meas hw_fourier y hw_cont
    rwa [periodizeHalf_eq_on (le_of_lt hy.1) hy.2] at h0'
  -- Since continuity points of monotone H are dense, right-continuity gives H x = x + 1/2 + c₀ on [-1/2, 1/2)!
  have hcont_dense : ∀ a b : ℝ, -1 / 2 ≤ a → a < b → b ≤ 1 / 2 →
      ∃ y ∈ Set.Ioo a b, ContinuousAt H y := by
    intro a b ha hab hb
    by_contra hall; push_neg at hall
    have hsub : Set.Ioo a b ⊆ {y : ℝ | ¬ ContinuousAt H y} := fun y hy => hall y hy
    have hcnt : (Set.Ioo a b).Countable := H.mono.countable_not_continuousAt.mono hsub
    exact absurd hcnt (not_countable_Ioo hab)
  have hH_eq_c : ∀ x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2 : ℝ), H x = x + 1 / 2 + c₀ := by
    intro x hx
    -- Approach x from the right by continuity points y_n ∈ (x, min(1/2, x + 1/(n+1)))!
    have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo x (min (1 / 2) (x + 1 / ((n : ℝ) + 1))), ContinuousAt H y := by
      intro n
      have hlt : x < min (1 / 2) (x + 1 / ((n : ℝ) + 1)) :=
        lt_min hx.2 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      exact hcont_dense x _ hx.1 hlt (min_le_left _ _)
    let yn : ℕ → ℝ := fun n => Classical.choose (hex n)
    have hyn_mem : ∀ n : ℕ, yn n ∈ Set.Ioo x (min (1 / 2) (x + 1 / ((n : ℝ) + 1))) :=
      fun n => (Classical.choose_spec (hex n)).1
    have hyn_cont : ∀ n : ℕ, ContinuousAt H (yn n) :=
      fun n => (Classical.choose_spec (hex n)).2
    have hyn_val : ∀ n : ℕ, H (yn n) = yn n + 1 / 2 + c₀ := fun n => by
      have hmem := hyn_mem n
      have h := hw_zero_cont (yn n) ⟨lt_of_le_of_lt hx.1 hmem.1, lt_of_lt_of_le hmem.2 (min_le_left _ _)⟩ (hyn_cont n)
      linarith
    have hyn_lim : Tendsto yn atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hmem := hyn_mem n
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
      have h1' : yn n - x < 1 / ((n : ℝ) + 1) := by linarith [lt_of_lt_of_le hmem.2 (min_le_right _ _)]
      have h2' : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have := (div_lt_iff₀ hε).mp this
        nlinarith
      linarith
    have hyn_ici : Tendsto yn atTop (nhdsWithin x (Set.Ici x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yn hyn_lim
        (Eventually.of_forall fun n => le_of_lt (hyn_mem n).1)
    have hH_lim1 : Tendsto (fun n => H (yn n)) atTop (nhds (H x)) :=
      (H.right_continuous x).tendsto.comp hyn_ici
    have hH_lim2 : Tendsto (fun n => H (yn n)) atTop (nhds (x + 1 / 2 + c₀)) := by
      simp_rw [hyn_val]
      exact (hyn_lim.add tendsto_const_nhds).add tendsto_const_nhds
    exact tendsto_nhds_unique hH_lim1 hH_lim2
  -- Now 0 ≤ H x ≤ 1 on [-1/2, 1/2) forces c₀ = 0!
  have hc₀_zero : c₀ = 0 := by
    have hge0 : 0 ≤ c₀ := by
      have h := (hH_bdd (-1 / 2)).1
      rw [hH_eq_c (-1 / 2) ⟨le_refl _, by norm_num⟩] at h; linarith
    have hle0 : c₀ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let x := max (-1 / 2 : ℝ) (1 / 2 - ε)
      have hx : x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2 : ℝ) := ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
      have h := (hH_bdd x).2
      rw [hH_eq_c x hx] at h
      have : 1 / 2 - ε ≤ x := le_max_right _ _
      linarith
    linarith
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [h1 (1 / 2) (le_refl _)]; norm_num
  · rw [hH_eq_c x ⟨hx.1, hlt⟩, hc₀_zero, add_zero]

set_option maxHeartbeats 400000 in
/-- **Corollary 2:** Two probability `StieltjesFunction`s supported strictly inside `[-a, a]`
(`0 < a < 1/2`) with equal integer Fourier coefficients are identical everywhere. -/
lemma stieltjes_eq_of_fourier_int_eq {F₁ F₂ : StieltjesFunction ℝ} {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2)
    (h1_0 : ∀ x < -a, F₁ x = 0) (h1_1 : ∀ x ≥ a, F₁ x = 1)
    (h2_0 : ∀ x < -a, F₂ x = 0) (h2_1 : ∀ x ≥ a, F₂ x = 1)
    (hf : ∀ k : ℤ, fourierM F₁.measure k = fourierM F₂.measure k) :
    ∀ x, F₁ x = F₂ x := by
  have h1_0' : ∀ x < -1 / 2, F₁ x = 0 := fun x hx => h1_0 x (by linarith)
  have h1_1' : ∀ x ≥ 1 / 2, F₁ x = 1 := fun x hx => h1_1 x (by linarith)
  have h2_0' : ∀ x < -1 / 2, F₂ x = 0 := fun x hx => h2_0 x (by linarith)
  have h2_1' : ∀ x ≥ 1 / 2, F₂ x = 1 := fun x hx => h2_1 x (by linarith)
  have hF1_bdd : ∀ x, 0 ≤ F₁ x ∧ F₁ x ≤ 1 := fun x =>
    ⟨by have := F₁.mono (show min x (-1) ≤ x from min_le_left _ _); rw [h1_0' (min x (-1)) (by linarith [min_le_right x (-1)])] at this; exact this,
     by have := F₁.mono (show x ≤ max x 1 from le_max_left _ _); rw [h1_1' (max x 1) (by linarith [le_max_right x 1])] at this; exact this⟩
  have hF2_bdd : ∀ x, 0 ≤ F₂ x ∧ F₂ x ≤ 1 := fun x =>
    ⟨by have := F₂.mono (show min x (-1) ≤ x from min_le_left _ _); rw [h2_0' (min x (-1)) (by linarith [min_le_right x (-1)])] at this; exact this,
     by have := F₂.mono (show x ≤ max x 1 from le_max_left _ _); rw [h2_1' (max x 1) (by linarith [le_max_right x 1])] at this; exact this⟩
  let c₀ : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (F₁ x - F₂ x)
  let w : ℝ → ℝ := periodizeHalf (fun x => F₁ x - F₂ x - c₀)
  have hw_fourier : ∀ k : ℤ, ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) = 0 := by
    intro k
    have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F₁ x - F₂ x - c₀ : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_pt : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne_pt] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hmem
      dsimp only [w]
      rw [periodizeHalf_eq_on (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hx)]
    rw [hcongr]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      rw [intervalIntegral.integral_ofReal,
          intervalIntegral.integral_sub (F₁.mono.intervalIntegrable.sub F₂.mono.intervalIntegrable)
            (continuous_const.intervalIntegrable _ _)]
      simp [c₀]; ring
    · have hibp1 := fourierM_stieltjes_ibp (F := F₁) (a := -1 / 2) (b := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) h1_0' h1_1' (k : ℝ)
      have hibp2 := fourierM_stieltjes_ibp (F := F₂) (a := -1 / 2) (b := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) h2_0' h2_1' (k : ℝ)
      have hcoeff_ne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hdiff0 : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₁ x : ℂ)) -
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₂ x : ℂ)) = 0 := by
        have hmul : (2 * Real.pi * Complex.I * (k : ℂ)) *
            ((∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₁ x : ℂ)) -
             (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₂ x : ℂ))) = 0 := by
          simp only [Complex.ofReal_intCast] at hibp1 hibp2
          linear_combination (hf k) - hibp1 + hibp2
        exact (mul_eq_zero.mp hmul).resolve_left hcoeff_ne
      have hint1 : IntervalIntegrable (fun x => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₁ x : ℂ)) volume (-1 / 2) (1 / 2) := by
        refine intervalIntegrable_of_bound
          ((by fun_prop : Continuous _).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp F₁.mono.measurable).aestronglyMeasurable)
          1 (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
            ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hF1_bdd x).1]; exact (hF1_bdd x).2
      have hint2 : IntervalIntegrable (fun x => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F₂ x : ℂ)) volume (-1 / 2) (1 / 2) := by
        refine intervalIntegrable_of_bound
          ((by fun_prop : Continuous _).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp F₂.mono.measurable).aestronglyMeasurable)
          1 (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
            ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hF2_bdd x).1]; exact (hF2_bdd x).2
      have hc0_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (c₀ : ℂ) = 0 := by
        rw [intervalIntegral.integral_mul_const]
        have h1' := integral_exp_int_eq_zero (k := -k) (neg_ne_zero.mpr hk) (-1 / 2)
        have h2' : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
        rw [h2'] at h1'
        have h3' : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = 0 := by
          simpa [neg_mul, mul_neg] using h1'
        rw [h3', zero_mul]
      have hsub12 : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F₁ x - F₂ x : ℝ) : ℂ) = 0 := by
        rw [← intervalIntegral.integral_sub hint1 hint2] at hdiff0
        simpa [mul_sub] using hdiff0
      have hsplit : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F₁ x - F₂ x - c₀ : ℝ) : ℂ) =
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F₁ x - F₂ x : ℝ) : ℂ)) -
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (c₀ : ℂ)) := by
        rw [← intervalIntegral.integral_sub (hint1.sub hint2 |> fun h => h.congr (fun x _ => by push_cast; ring))
            ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun x _ => ?_; push_cast; ring
      rw [hsplit, hsub12, hc0_int, sub_self]
  have hw_meas : Measurable w := by
    unfold w periodizeHalf
    have hfl : Measurable (fun x : ℝ => x - (⌊x + 1 / 2⌋ : ℝ)) :=
      measurable_id.sub ((measurable_from_top : Measurable ((↑) : ℤ → ℝ)).comp (Int.measurable_floor.comp (measurable_id.add measurable_const)))
    exact ((F₁.mono.measurable.sub F₂.mono.measurable).sub measurable_const).comp hfl
  have hw_bdd : ∀ x, |w x| ≤ 2 + |c₀| := by
    intro x; unfold w periodizeHalf
    have hb1 := hF1_bdd (x - (⌊x + 1 / 2⌋ : ℝ))
    have hb2 := hF2_bdd (x - (⌊x + 1 / 2⌋ : ℝ))
    rw [abs_le]; constructor <;> linarith [neg_abs_le c₀, le_abs_self c₀]
  -- At every common continuity point y ∈ (-1/2, 1/2), F₁ y - F₂ y = c₀!
  have hcont_zero : ∀ y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), ContinuousAt F₁ y → ContinuousAt F₂ y →
      F₁ y - F₂ y = c₀ := by
    intro y hy hc1 hc2
    have hw_cont : ContinuousAt w y := by
      have hev : w =ᶠ[nhds y] (fun x => F₁ x - F₂ x - c₀) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
        exact periodizeHalf_eq_on (le_of_lt hx.1) hx.2
      exact ((hc1.sub hc2).sub continuousAt_const).congr hev.symm
    have h0' := fejer_uniqueness (periodizeHalf_periodic _) (by positivity) hw_bdd hw_meas hw_fourier y hw_cont
    rw [periodizeHalf_eq_on (le_of_lt hy.1) hy.2] at h0'
    linarith
  -- Evaluate at a common continuity point in (-1/2, -a) (nonempty since a < 1/2!) to get c₀ = 0!
  have hdense : ∀ u v : ℝ, -1 / 2 ≤ u → u < v → v ≤ 1 / 2 →
      ∃ y ∈ Set.Ioo u v, ContinuousAt F₁ y ∧ ContinuousAt F₂ y := by
    intro u v hu huv hv
    by_contra hall; push_neg at hall
    have hsub : Set.Ioo u v ⊆ {y | ¬ ContinuousAt F₁ y} ∪ {y | ¬ ContinuousAt F₂ y} := by
      intro y hy
      by_cases h1 : ContinuousAt F₁ y
      · exact Or.inr (hall y hy h1)
      · exact Or.inl h1
    have hcnt := (F₁.mono.countable_not_continuousAt.union F₂.mono.countable_not_continuousAt).mono hsub
    exact absurd hcnt (not_countable_Ioo huv)
  have hc₀_zero : c₀ = 0 := by
    obtain ⟨y, hy, hc1, hc2⟩ := hdense (-1 / 2) (-a) (le_refl _) (by linarith) (by linarith)
    have h := hcont_zero y ⟨hy.1, by linarith [hy.2]⟩ hc1 hc2
    rw [h1_0 y hy.2, h2_0 y hy.2, sub_self] at h
    exact h.symm
  -- Right-continuity gives F₁ x = F₂ x on [-1/2, 1/2), and outside [-1/2, 1/2) both are 0 or 1!
  intro x
  rcases lt_or_ge x (-1 / 2) with hlt | hge
  · rw [h1_0' x hlt, h2_0' x hlt]
  · rcases lt_or_ge x (1 / 2) with hlt2 | hge2
    · have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo x (min (1 / 2) (x + 1 / ((n : ℝ) + 1))),
          ContinuousAt F₁ y ∧ ContinuousAt F₂ y := fun n =>
        hdense x _ hge (lt_min hlt2 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) (min_le_left _ _)
      let yn : ℕ → ℝ := fun n => Classical.choose (hex n)
      have hyn_mem := fun n => (Classical.choose_spec (hex n)).1
      have hyn_eq : ∀ n, F₁ (yn n) = F₂ (yn n) := fun n => by
        have h := hcont_zero (yn n) ⟨lt_of_le_of_lt hge (hyn_mem n).1, lt_of_lt_of_le (hyn_mem n).2 (min_le_left _ _)⟩
          (Classical.choose_spec (hex n)).2.1 (Classical.choose_spec (hex n)).2.2
        linarith
      have hyn_lim : Tendsto yn atTop (nhds x) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hyn_mem n).1)]
        have h1' : yn n - x < 1 / ((n : ℝ) + 1) := by linarith [lt_of_lt_of_le (hyn_mem n).2 (min_le_right _ _)]
        have h2' : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          have := (div_lt_iff₀ hε).mp this; nlinarith
        linarith
      have hyn_ici : Tendsto yn atTop (nhdsWithin x (Set.Ici x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yn hyn_lim
          (Eventually.of_forall fun n => le_of_lt (hyn_mem n).1)
      have hl1 : Tendsto (fun n => F₁ (yn n)) atTop (nhds (F₁ x)) := (F₁.right_continuous x).tendsto.comp hyn_ici
      have hl2 : Tendsto (fun n => F₂ (yn n)) atTop (nhds (F₂ x)) := (F₂.right_continuous x).tendsto.comp hyn_ici
      exact tendsto_nhds_unique (hl1.congr hyn_eq) hl2
    · rw [h1_1' x hge2, h2_1' x hge2]

set_option maxHeartbeats 400000 in
/-- **Corollary 3 (`1/d`-periodicity):** If `F : StieltjesFunction` is a probability CDF
supported on `[0, 1]` and `fourierM F.measure k = 0` for every integer `k` not divisible by `d`
(`d ≥ 2`), then `F (x + 1 / d) = F x + 1 / d` for all `x ∈ [0, 1 - 1 / d)`. -/
lemma stieltjes_periodic_of_fourier_dvd {F : StieltjesFunction ℝ} {d : ℕ} (hd : 2 ≤ d)
    (h0 : ∀ x < 0, F x = 0) (h1 : ∀ x ≥ 1, F x = 1)
    (hf : ∀ k : ℤ, ¬ ((d : ℤ) ∣ k) → fourierM F.measure k = 0) :
    ∀ x ∈ Set.Ico (0 : ℝ) (1 - 1 / (d : ℝ)), F (x + 1 / (d : ℝ)) = F x + 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hF_bdd : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun x =>
    ⟨by have := F.mono (show min x (-1) ≤ x from min_le_left _ _); rw [h0 (min x (-1)) (by linarith [min_le_right x (-1)])] at this; exact this,
     by have := F.mono (show x ≤ max x 1 from le_max_left _ _); rw [h1 (max x 1) (by linarith [le_max_right x 1])] at this; exact this⟩
  -- Define 1-periodic W(x) = periodizeUnit (fun t => F t - t) x, and w(x) = W(x + 1/d) - W(x)!
  let W : ℝ → ℝ := periodizeUnit (fun t => F t - t)
  let w : ℝ → ℝ := fun x => W (x + 1 / (d : ℝ)) - W x
  have hW_per : Function.Periodic W 1 := periodizeUnit_periodic _
  have hw_per : Function.Periodic w 1 := fun x => by
    dsimp [w]; rw [show x + 1 + 1 / (d : ℝ) = (x + 1 / (d : ℝ)) + 1 by ring, hW_per, hW_per]
  -- Compute integer Fourier coefficients of W: for k ≠ 0, ∫_0^1 e^{-2π i k x} W(x) dx = fourierM F.measure k / (2π i k)
  have hW_fourier : ∀ k : ℤ, k ≠ 0 →
      (2 * Real.pi * Complex.I * (k : ℂ)) *
        ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ) =
      fourierM F.measure k := by
    intro k hk
    have hcongr : ∫ x in (0 : ℝ)..(1 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ) =
        ∫ x in (0 : ℝ)..(1 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F x - x : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      dsimp only [W]
      rw [periodizeUnit_eq_on (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hx)]
    rw [hcongr]
    have hibp := fourierM_stieltjes_ibp (F := F) (a := 0) (b := 1) (c := 1)
      (by norm_num) (by norm_num) h0 h1 (k : ℝ)
    -- Also ∫_0^1 exp(-2π i k x) * x dx = -1 / (2π i k)
    have hint_x : (2 * Real.pi * Complex.I * (k : ℂ)) *
        ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (x : ℂ) = -1 := by
      let α : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
      have hα_ne : α ≠ 0 := by
        dsimp [α]
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk))
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
          HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) * (t : ℂ) / α - Complex.exp (α * (t : ℂ)) / α ^ 2)
            (Complex.exp (α * (x : ℂ)) * (x : ℂ)) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
        have hexp := hlin.cexp
        have htx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        exact ((hexp.mul htx).div_const α |>.sub (hexp.div_const (α ^ 2))).congr_deriv (by field_simp [hα_ne]; ring)
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have hexp1 : Complex.exp α = 1 := by
        have : α = (-k : ℤ) * (2 * Real.pi * Complex.I) := by dsimp [α]; push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have hint_eq : ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (α * (x : ℂ)) * (x : ℂ) = 1 / α := by
        rw [heval]; simp [hexp1]
      have hrew : ∫ x in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (x : ℂ) = 1 / α := by
        simpa [α, neg_mul] using hint_eq
      rw [hrew]; dsimp [α]; field_simp [hα_ne]
    have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ))) = 1 := by
      have : -(2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = (-k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hintF : IntervalIntegrable (fun x => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F x : ℂ)) volume 0 1 := by
      refine intervalIntegrable_of_bound
        ((by fun_prop : Continuous _).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp F.mono.measurable).aestronglyMeasurable)
        1 (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
          ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hF_bdd x).1]; exact (hF_bdd x).2
    have hsplit : ∫ x in (0 : ℝ)..(1 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((F x - x : ℝ) : ℂ) =
        (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (F x : ℂ)) -
        (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (x : ℂ)) := by
      rw [← intervalIntegral.integral_sub hintF ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_; push_cast; ring
    rw [hsplit, mul_sub, hint_x]
    simp only [Complex.ofReal_one, Complex.ofReal_intCast, one_mul, hexp1] at hibp
    linear_combination -hibp
  -- Show ALL integer Fourier coefficients of w vanish!
  have hw_fourier : ∀ k : ℤ, ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) = 0 := by
    intro k
    -- Shift integral from [-1/2, 1/2] to [0, 1] by 1-periodicity
    have hper_f : Function.Periodic (fun x : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ)) 1 := by
      intro x
      have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
        have h1' : -(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
            -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h1', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only; rw [hexp, hw_per x]
    have hshift0 := hper_f.intervalIntegral_add_eq (-1 / 2) 0
    have hb1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    have hb2 : (0 : ℝ) + 1 = 1 := by ring
    rw [hb1, hb2] at hshift0
    rw [hshift0]
    -- Expand w(x) = W(x + 1/d) - W(x):
    -- ∫_0^1 e^{-2π i k x} W(x + 1/d) dx = e^{2π i k / d} ∫_0^1 e^{-2π i k x} W(x) dx!
    have hW_meas : Measurable W := by
      unfold W periodizeUnit
      exact (F.mono.measurable.sub measurable_id).comp (measurable_id.sub ((measurable_from_top : Measurable ((↑) : ℤ → ℝ)).comp Int.measurable_floor))
    have hW_int : ∀ s : ℝ, IntervalIntegrable (fun x : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W (x + s) : ℂ)) volume 0 1 := by
      intro s
      refine intervalIntegrable_of_bound
        ((by fun_prop : Continuous _).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.measurable.comp (hW_meas.comp (measurable_id.add measurable_const))).aestronglyMeasurable)
        2 (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
          ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul]
      change |F (x + s - (⌊x + s⌋ : ℝ)) - (x + s - (⌊x + s⌋ : ℝ))| ≤ 2
      have hfl1 := Int.floor_le (x + s)
      have hfl2 := Int.lt_floor_add_one (x + s)
      have hb := hF_bdd (x + s - (⌊x + s⌋ : ℝ))
      rw [abs_le]; constructor <;> linarith
    have hsplit : ∫ x in (0 : ℝ)..(1 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) - 1) *
        ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ) := by
      have h1' : ∫ x in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (w x : ℂ) =
          (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W (x + 1 / (d : ℝ)) : ℂ)) -
          (∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ)) := by
        rw [← intervalIntegral.integral_sub (hW_int (1 / (d : ℝ))) (by simpa using hW_int 0)]
        refine intervalIntegral.integral_congr fun x _ => ?_; dsimp [w]; push_cast; ring
      rw [h1']
      have h2' : ∫ x in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W (x + 1 / (d : ℝ)) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) *
          ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ) := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (W u : ℂ))
          (1 / (d : ℝ)) (a := 0) (b := 1)
        have hper_W : Function.Periodic (fun u : ℝ =>
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (W u : ℂ)) 1 := by
          intro u
          have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ))) =
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) := by
            have h' : -(2 * Real.pi * Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ)) =
                -(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
            rw [h', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          dsimp only; rw [hexp, hW_per u]
        have hshift := hper_W.intervalIntegral_add_eq (1 / (d : ℝ)) 0
        have hb : 1 / (d : ℝ) + 1 = 1 + 1 / (d : ℝ) := by ring
        rw [hb, zero_add] at hshift
        rw [zero_add] at hcomp
        rw [hshift] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; field_simp; ring
      rw [h2']; ring
    rw [hsplit]
    by_cases hdvd : (d : ℤ) ∣ k
    · rcases hdvd with ⟨m, rfl⟩
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((d * m : ℤ) : ℂ) / (d : ℂ)) = 1 := by
        have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew : 2 * Real.pi * Complex.I * ((d * m : ℤ) : ℂ) / (d : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, sub_self, zero_mul]
    · have hk_ne : k ≠ 0 := fun h0' => hdvd (h0' ▸ dvd_zero _)
      have hcoeff_ne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk_ne)
      have hW0 : ∫ x in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (W x : ℂ) = 0 := by
        have h := hW_fourier k hk_ne
        rw [hf k hdvd] at h
        exact (mul_eq_zero.mp h).resolve_left hcoeff_ne
      rw [hW0, mul_zero]
  -- Apply Fejér uniqueness to w!
  have hw_meas : Measurable w := by
    have hW_meas : Measurable W := by
      unfold W periodizeUnit
      exact (F.mono.measurable.sub measurable_id).comp (measurable_id.sub ((measurable_from_top : Measurable ((↑) : ℤ → ℝ)).comp Int.measurable_floor))
    exact (hW_meas.comp (measurable_id.add measurable_const)).sub hW_meas
  have hw_bdd : ∀ x, |w x| ≤ 4 := by
    intro x
    have hW_b : ∀ t, |W t| ≤ 2 := fun t => by
      change |F (t - (⌊t⌋ : ℝ)) - (t - (⌊t⌋ : ℝ))| ≤ 2
      have hfl1 := Int.floor_le t; have hfl2 := Int.lt_floor_add_one t
      have hb := hF_bdd (t - (⌊t⌋ : ℝ))
      rw [abs_le]; constructor <;> linarith
    calc |W (x + 1 / (d : ℝ)) - W x| ≤ |W (x + 1 / (d : ℝ))| + |W x| := abs_sub _ _
      _ ≤ 2 + 2 := add_le_add (hW_b _) (hW_b _)
      _ = 4 := by norm_num
  have hcont_zero : ∀ y ∈ Set.Ioo (0 : ℝ) (1 - 1 / (d : ℝ)),
      ContinuousAt F y → ContinuousAt F (y + 1 / (d : ℝ)) →
      F (y + 1 / (d : ℝ)) = F y + 1 / (d : ℝ) := by
    intro y hy hc1 hc2
    have hw_cont : ContinuousAt w y := by
      have hev : w =ᶠ[nhds y] (fun x => (F (x + 1 / (d : ℝ)) - (x + 1 / (d : ℝ))) - (F x - x)) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
        dsimp [w, W]
        rw [periodizeUnit_eq_on (by linarith [hx.1, show (0 : ℝ) < 1 / (d : ℝ) by positivity]) (by linarith [hx.2]),
            periodizeUnit_eq_on (le_of_lt hx.1) (by linarith [hx.2, show (0 : ℝ) < 1 / (d : ℝ) by positivity])]
      have hc_shift : ContinuousAt (fun x => F (x + 1 / (d : ℝ))) y :=
        ContinuousAt.comp (f := fun x : ℝ => x + 1 / (d : ℝ)) (g := (F : ℝ → ℝ))
          hc2 (continuousAt_id.add continuousAt_const)
      exact (((hc_shift.sub (continuousAt_id.add continuousAt_const)).sub
        (hc1.sub continuousAt_id))).congr hev.symm
    have h0' := fejer_uniqueness hw_per (by norm_num) hw_bdd hw_meas hw_fourier y hw_cont
    dsimp [w, W] at h0'
    rw [periodizeUnit_eq_on (by linarith [hy.1, show (0 : ℝ) < 1 / (d : ℝ) by positivity]) (by linarith [hy.2]),
        periodizeUnit_eq_on (le_of_lt hy.1) (by linarith [hy.2, show (0 : ℝ) < 1 / (d : ℝ) by positivity])] at h0'
    linarith
  -- Right-continuity extends from dense common continuity points to all of [0, 1 - 1/d)!
  intro x hx
  have hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 - 1 / (d : ℝ) →
      ∃ y ∈ Set.Ioo u v, ContinuousAt F y ∧ ContinuousAt F (y + 1 / (d : ℝ)) := by
    intro u v hu huv hv
    by_contra hall; push_neg at hall
    let S₂ : Set ℝ := (· + 1 / (d : ℝ)) ⁻¹' {z | ¬ ContinuousAt F z}
    have hS₂_cnt : S₂.Countable := by
      have heq : S₂ = (· - 1 / (d : ℝ)) '' {z | ¬ ContinuousAt F z} := by
        ext y; simp only [S₂, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun h => ⟨y + 1 / (d : ℝ), h, by ring⟩, fun ⟨z, hz, hy⟩ => by rw [← hy, sub_add_cancel]; exact hz⟩
      rw [heq]; exact F.mono.countable_not_continuousAt.image _
    have hsub : Set.Ioo u v ⊆ {y | ¬ ContinuousAt F y} ∪ S₂ := by
      intro y hy
      by_cases h1' : ContinuousAt F y
      · exact Or.inr (hall y hy h1')
      · exact Or.inl h1'
    exact absurd ((F.mono.countable_not_continuousAt.union hS₂_cnt).mono hsub) (not_countable_Ioo huv)
  have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo x (min (1 - 1 / (d : ℝ)) (x + 1 / ((n : ℝ) + 1))),
      ContinuousAt F y ∧ ContinuousAt F (y + 1 / (d : ℝ)) := fun n =>
    hdense x _ hx.1 (lt_min hx.2 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) (min_le_left _ _)
  let yn : ℕ → ℝ := fun n => Classical.choose (hex n)
  have hyn_mem := fun n => (Classical.choose_spec (hex n)).1
  have hyn_eq : ∀ n, F (yn n + 1 / (d : ℝ)) = F (yn n) + 1 / (d : ℝ) := fun n =>
    hcont_zero (yn n) ⟨lt_of_le_of_lt hx.1 (hyn_mem n).1, lt_of_lt_of_le (hyn_mem n).2 (min_le_left _ _)⟩
      (Classical.choose_spec (hex n)).2.1 (Classical.choose_spec (hex n)).2.2
  have hyn_lim : Tendsto yn atTop (nhds x) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hyn_mem n).1)]
    have h1' : yn n - x < 1 / ((n : ℝ) + 1) := by linarith [lt_of_lt_of_le (hyn_mem n).2 (min_le_right _ _)]
    have h2' : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have := (div_lt_iff₀ hε).mp this; nlinarith
    linarith
  have hyn_ici : Tendsto yn atTop (nhdsWithin x (Set.Ici x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yn hyn_lim
      (Eventually.of_forall fun n => le_of_lt (hyn_mem n).1)
  have hyn_shift_ici : Tendsto (fun n => yn n + 1 / (d : ℝ)) atTop (nhdsWithin (x + 1 / (d : ℝ)) (Set.Ici (x + 1 / (d : ℝ)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n => yn n + 1 / (d : ℝ)) (hyn_lim.add tendsto_const_nhds)
      (Eventually.of_forall fun n => show x + 1 / (d : ℝ) ≤ yn n + 1 / (d : ℝ) by linarith [(hyn_mem n).1])
  have hl1 : Tendsto (fun n => F (yn n + 1 / (d : ℝ))) atTop (nhds (F (x + 1 / (d : ℝ)))) :=
    (F.right_continuous (x + 1 / (d : ℝ))).tendsto.comp hyn_shift_ici
  have hl2 : Tendsto (fun n => F (yn n) + 1 / (d : ℝ)) atTop (nhds (F x + 1 / (d : ℝ))) :=
    ((F.right_continuous x).tendsto.comp hyn_ici).add (tendsto_const_nhds (x := 1 / (d : ℝ)))
  exact tendsto_nhds_unique (hl1.congr hyn_eq) hl2

/-! ### Part 5: Binary Splitting Theorem for `r_ν ∈ (1/4, 3/8)` and `F(t) G(t) ≤ κ t` (`κ < 8/5`) -/

private lemma measurable_add_prod : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
  measurable_fst.add measurable_snd

private lemma complex_re_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma complex_im_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (Complex.imCLM.integral_comp_comm hf).symm

/-- Convolution of two finite Borel measures on `ℝ`. -/
def convM (μ ν : Measure ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)

private lemma convM_add_left (μ₁ μ₂ ν : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν] :
    convM (μ₁ + μ₂) ν = convM μ₁ ν + convM μ₂ ν := by
  ext s hs
  have hpre : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) := measurable_add_prod hs
  simp only [convM, Measure.add_apply, Measure.map_apply measurable_add_prod hs]
  rw [Measure.prod_apply hpre, Measure.prod_apply hpre, Measure.prod_apply hpre, lintegral_add_measure]

private lemma convM_smul_left (c : ENNReal) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hc : c ≠ ⊤) :
    convM (c • μ) ν = c • convM μ ν := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ _)⟩
  ext s hs
  have hpre : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) := measurable_add_prod hs
  simp only [convM, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_add_prod hs]
  rw [Measure.prod_apply hpre, Measure.prod_apply hpre, lintegral_smul_measure, smul_eq_mul]

lemma fourierM_convM {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : ℝ) :
    fourierM (convM μ ν) ξ = fourierM μ ξ * fourierM ν ξ := by
  unfold fourierM convM
  have hf_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) := by fun_prop
  rw [integral_map measurable_add_prod.aemeasurable hf_cont.aestronglyMeasurable]
  have hsplit : ∀ p : ℝ × ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * ((p.1 + p.2 : ℝ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (p.1 : ℂ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (p.2 : ℂ))) := by
    intro p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit]
  exact MeasureTheory.integral_prod_mul
    (f := fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))))
    (g := fun y : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))))

/-- Right-shift of a `StieltjesFunction` by `s`: `x ↦ F (x + s)` (translates the measure by `-s`). -/
def shiftStieltjes (F : StieltjesFunction ℝ) (s : ℝ) : StieltjesFunction ℝ where
  toFun x := F (x + s)
  mono' _ _ h := F.mono (by linarith)
  right_continuous' x :=
    ContinuousWithinAt.comp (f := fun t : ℝ => t + s) (g := (F : ℝ → ℝ))
      (F.right_continuous (x + s))
      (continuousWithinAt_id.add continuousWithinAt_const)
      (fun t ht => by change x + s ≤ t + s; linarith [Set.mem_Ici.mp ht])

lemma fourierM_shiftStieltjes {F : StieltjesFunction ℝ} {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (h0 : ∀ x < a, F x = 0) (h1 : ∀ x ≥ b, F x = c) (s ξ : ℝ) :
    fourierM (shiftStieltjes F s).measure ξ =
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ)) * fourierM F.measure ξ := by
  have h0s : ∀ x < a - s, shiftStieltjes F s x = 0 := fun x hx => h0 (x + s) (by linarith)
  have h1s : ∀ x ≥ b - s, shiftStieltjes F s x = c := fun x hx => h1 (x + s) (by linarith)
  rw [fourierM_stieltjes_ibp (by linarith : a - s < b - s) hc h0s h1s ξ,
      fourierM_stieltjes_ibp hab hc h0 h1 ξ]
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))) * (F u : ℂ)) s
    (a := a - s) (b := b - s)
  have hb1 : a - s + s = a := by ring
  have hb2 : b - s + s = b := by ring
  rw [hb1, hb2] at hcomp
  have hint_eq : ∫ y in (a - s)..(b - s),
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (shiftStieltjes F s y : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (s : ℂ)) *
      ∫ u in a..b, Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ))) * (F u : ℂ) := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [shiftStieltjes]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint_eq, mul_add]
  congr 1
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · ring

/-- Reflection of a finite measure on `ℝ`: `μ_rev = μ.map (-·)`. -/
def revM (μ : Measure ℝ) : Measure ℝ := Measure.map (fun x : ℝ => -x) μ

lemma fourierM_revM {μ : Measure ℝ} [IsFiniteMeasure μ] (ξ : ℝ) :
    fourierM (revM μ) ξ = starRingEnd ℂ (fourierM μ ξ) := by
  unfold fourierM revM
  rw [integral_map measurable_neg.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma revM_convM (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    revM (convM μ ν) = convM (revM μ) (revM ν) := by
  have : IsFiniteMeasure (revM μ) := by unfold revM; infer_instance
  have : IsFiniteMeasure (revM ν) := by unfold revM; infer_instance
  have hprod : (revM μ).prod (revM ν) = Measure.map (Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) (μ.prod ν) := by
    refine Measure.prod_eq (μ := revM μ) (ν := revM ν) fun s t hs ht => ?_
    rw [Measure.map_apply (measurable_neg.prodMap measurable_neg) (hs.prod ht)]
    have hpre : Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ) ⁻¹' (s ×ˢ t) =
        (Neg.neg ⁻¹' s) ×ˢ (Neg.neg ⁻¹' t) := rfl
    rw [hpre, Measure.prod_prod, revM, revM, Measure.map_apply measurable_neg hs, Measure.map_apply measurable_neg ht]
  calc revM (convM μ ν)
      = Measure.map ((fun x : ℝ => -x) ∘ (fun p : ℝ × ℝ => p.1 + p.2)) (μ.prod ν) := by
          unfold revM convM; exact Measure.map_map measurable_neg measurable_add_prod
    _ = Measure.map ((fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) (μ.prod ν) := by
          congr 1; ext p; simp only [Function.comp_apply, Prod.map]; ring
    _ = Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (Measure.map (Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) (μ.prod ν)) :=
          (Measure.map_map measurable_add_prod (measurable_neg.prodMap measurable_neg)).symm
    _ = convM (revM μ) (revM ν) := by rw [← hprod]; rfl

/-- Right-continuous CDF of a finite Borel measure on `ℝ` vanishing on `(-∞, a)`. -/
def cdfOfMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] : StieltjesFunction ℝ where
  toFun x := (μ (Set.Iic x)).toReal
  mono' _ _ h := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr h))
  right_continuous' x := by
    -- Right-continuity of x ↦ μ(Iic x) from continuity from above of finite measures!
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Countable intersection ⋂_n Iic(x + 1/(n+1)) = Iic x
    have hInter : (⋂ n : ℕ, Set.Iic (x + 1 / ((n : ℝ) + 1))) = Set.Iic x := by
      ext t; simp only [Set.mem_iInter, Set.mem_Iic]
      constructor
      · intro h
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
        have h1' : 1 / ((n : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ).mp hn; nlinarith
        linarith [h n]
      · intro ht n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hanti : Antitone (fun n : ℕ => Set.Iic (x + 1 / ((n : ℝ) + 1))) := by
      intro m n hmn t ht
      simp only [Set.mem_Iic] at ht ⊢
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hInter] at hlim
    have hlim_real : Tendsto (fun n : ℕ => (μ (Set.Iic (x + 1 / ((n : ℝ) + 1)))).toReal)
        atTop (nhds (μ (Set.Iic x)).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_real) ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun t ht hdist => ?_⟩
    have hxt : x ≤ t := ht
    have htN : t < x + 1 / ((N : ℝ) + 1) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist; linarith
    have h1 : (μ (Set.Iic x)).toReal ≤ (μ (Set.Iic t)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hxt))
    have h2 : (μ (Set.Iic t)).toReal ≤ (μ (Set.Iic (x + 1 / ((N : ℝ) + 1)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr (le_of_lt htN)))
    have h3 := hN N (le_refl N)
    rw [Real.dist_eq, abs_of_nonneg (by
      exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])))))] at h3
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

lemma cdfOfMeasure_measure_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (h0 : μ (Set.Iio a) = 0) :
    (cdfOfMeasure μ).measure = μ := by
  -- Two finite Borel measures on ℝ agreeing on all Ioc u v are equal!
  apply Measure.ext_of_Ioc
  intro u v huv
  rw [StieltjesFunction.measure_Ioc]
  dsimp [cdfOfMeasure]
  have hsub : Set.Iic v = Set.Iic u ∪ Set.Ioc u v := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hv => by rcases le_or_gt x u with h | h; exact Or.inl h; exact Or.inr ⟨h, hv⟩,
           fun h => by rcases h with h | h; exact le_trans h (le_of_lt huv); exact h.2⟩
  have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [Set.mem_Iic.mp h1, (Set.mem_Ioc.mp h2).1]
  have hadd := measure_union hdisj measurableSet_Ioc (μ := μ)
  rw [← hsub] at hadd
  have hle : (μ (Set.Iic u)).toReal ≤ (μ (Set.Iic v)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr (le_of_lt huv)))
  rw [hadd, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      add_sub_cancel_left, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma convM_supp_half {a b : ℝ} (hab : a + b = 1 / 2)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc (-a) a)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc (-b) b)ᶜ = 0) :
    (convM μ₁ μ₂) (Set.Iio (-1 / 2)) = 0 ∧ (convM μ₁ μ₂) (Set.Ioi (1 / 2)) = 0 := by
  have hpre1 : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio (-1 / 2) ⊆
      (Set.Icc (-a) a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_Icc, Set.mem_univ, and_true, true_and] at hp ⊢
    by_contra hnot; push Not at hnot; linarith [hnot.1.1, hnot.2.1]
  have hpre2 : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioi (1 / 2) ⊆
      (Set.Icc (-a) a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_Icc, Set.mem_univ, and_true, true_and] at hp ⊢
    by_contra hnot; push Not at hnot; linarith [hnot.1.2, hnot.2.2]
  have hnull_union : (μ₁.prod μ₂) ((Set.Icc (-a) a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hμ₁, zero_mul]
    · rw [Measure.prod_prod, hμ₂, mul_zero]
  constructor
  · rw [convM, Measure.map_apply measurable_add_prod measurableSet_Iio]
    exact measure_mono_null hpre1 hnull_union
  · rw [convM, Measure.map_apply measurable_add_prod measurableSet_Ioi]
    exact measure_mono_null hpre2 hnull_union

set_option maxHeartbeats 800000 in
/-- Part 5a: Centered Fourier convolution identity, integer zeros, non-integer nonvanishing,
and identification `convM Ft.measure Gt.measure = volume.restrict [-1/2, 1/2]`. -/
private lemma binary_centered_props {F G : StieltjesFunction ℝ} {r_ν : ℝ}
    (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) :
    let a : ℝ := (1 - r_ν) / 2
    let b : ℝ := r_ν / 2
    let Ft := shiftStieltjes F a
    let Gt := shiftStieltjes G b
    (∀ ξ : ℝ, fourierM Ft.measure ξ * fourierM Gt.measure ξ =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) ∧
    (∀ k : ℤ, k ≠ 0 → fourierM Ft.measure k * fourierM Gt.measure k = 0) ∧
    (∀ ξ : ℝ, (∀ k : ℤ, k ≠ 0 → ξ ≠ (k : ℝ)) → fourierM Ft.measure ξ * fourierM Gt.measure ξ ≠ 0) ∧
    convM Ft.measure Gt.measure = volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
  intro a b Ft Gt
  have hab : a + b = 1 / 2 := by dsimp [a, b]; ring
  have hF1' : ∀ x ≥ 1, F x = 1 := fun x hx => hF1 x (by linarith)
  have hG1' : ∀ x ≥ 1, G x = 1 := fun x hx => hG1 x (by linarith)
  have hFt0 : ∀ x < -a, Ft x = 0 := fun x hx => hF0 (x + a) (by linarith)
  have hFt1 : ∀ x ≥ a, Ft x = 1 := fun x hx => hF1 (x + a) (by dsimp [a] at *; linarith)
  have hGt0 : ∀ x < -b, Gt x = 0 := fun x hx => hG0 (x + b) (by linarith)
  have hGt1 : ∀ x ≥ b, Gt x = 1 := fun x hx => hG1 (x + b) (by dsimp [b] at *; linarith)
  obtain ⟨hFt_Iio, hFt_Ioi, hFt_univ, _⟩ := stieltjes_measure_support (by dsimp [a]; linarith : -a < a) (by norm_num) hFt0 hFt1
  obtain ⟨hGt_Iio, hGt_Ioi, hGt_univ, _⟩ := stieltjes_measure_support (by dsimp [b]; linarith : -b < b) (by norm_num) hGt0 hGt1
  have : IsFiniteMeasure Ft.measure := ⟨by rw [hFt_univ]; simp⟩
  have : IsFiniteMeasure Gt.measure := ⟨by rw [hGt_univ]; simp⟩
  have hFt_comp : Ft.measure (Set.Icc (-a) a)ᶜ = 0 := by
    have : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hFt_Iio hFt_Ioi
  have hGt_comp : Gt.measure (Set.Icc (-b) b)ᶜ = 0 := by
    have : (Set.Icc (-b) b)ᶜ = Set.Iio (-b) ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hGt_Iio hGt_Ioi
  have hconv_t : ∀ ξ : ℝ, fourierM Ft.measure ξ * fourierM Gt.measure ξ =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) := by
    intro ξ
    rw [fourierM_shiftStieltjes (by norm_num : (0 : ℝ) < 1) (by norm_num) hF0 hF1' a ξ,
        fourierM_shiftStieltjes (by norm_num : (0 : ℝ) < 1) (by norm_num) hG0 hG1' b ξ]
    have hmul : (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)) * fourierM F.measure ξ) *
        (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (b : ℂ)) * fourierM G.measure ξ) =
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
          (fourierM F.measure ξ * fourierM G.measure ξ) := by
      calc _ = (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (b : ℂ))) *
                (fourierM F.measure ξ * fourierM G.measure ξ) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((a + b : ℝ) : ℂ)) *
              (fourierM F.measure ξ * fourierM G.measure ξ) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by rw [hab]
    rw [hmul, hconv ξ]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)))) (1 / 2 : ℝ)
      (a := -1 / 2) (b := 1 / 2)
    have hb1 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by ring
    have hb2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    rw [hb1, hb2] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hzero_int : ∀ k : ℤ, k ≠ 0 → fourierM Ft.measure k * fourierM Gt.measure k = 0 := by
    intro k hk
    rw [hconv_t (k : ℝ)]
    have h1 := integral_exp_int_eq_zero (k := -k) (neg_ne_zero.mpr hk) (-1 / 2)
    have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rw [h2] at h1
    simpa [neg_mul, mul_neg] using h1
  have hne_nonint : ∀ ξ : ℝ, (∀ k : ℤ, k ≠ 0 → ξ ≠ (k : ℝ)) →
      fourierM Ft.measure ξ * fourierM Gt.measure ξ ≠ 0 := by
    intro ξ hξ
    rw [hconv_t ξ]
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp; norm_num
    · let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
      have hc_ne : c ≠ 0 := by
        dsimp [c]
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ0))
      have heval : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (c * (t : ℂ)) =
          (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - Complex.exp (c * ((-1 / 2 : ℝ) : ℂ))) / c :=
        integral_exp_mul_eq hc_ne (-1 / 2) (1 / 2)
      have hrew : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) =
          (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - Complex.exp (c * ((-1 / 2 : ℝ) : ℂ))) / c := by
        simpa [c, neg_mul] using heval
      rw [hrew]
      intro h0
      have hnum0 := (div_eq_zero_iff.mp h0).resolve_right hc_ne
      have heq : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := sub_eq_zero.mp hnum0
      have h1 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ) - c * ((-1 / 2 : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hre : c * ((1 / 2 : ℝ) : ℂ) - c * ((-1 / 2 : ℝ) : ℂ) = ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      have hrhs : (n : ℂ) * (2 * Real.pi * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hre, hrhs] at hn
      have hIm := congrArg Complex.im hn
      simp only [Complex.mul_I_im, Complex.ofReal_re] at hIm
      have hξ_eq : ξ = ((-n : ℤ) : ℝ) := by
        push_cast; nlinarith [Real.pi_pos]
      have hn_ne : (-n : ℤ) ≠ 0 := by intro h; rw [h, Int.cast_zero] at hξ_eq; exact hξ0 hξ_eq
      exact hξ (-n) hn_ne hξ_eq
  have hconv_eq_vol : convM Ft.measure Gt.measure = volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have : IsFiniteMeasure (convM Ft.measure Gt.measure) := by unfold convM; infer_instance
    obtain ⟨hIio, hIoi⟩ := convM_supp_half hab Ft.measure Gt.measure hFt_comp hGt_comp
    let H := cdfOfMeasure (convM Ft.measure Gt.measure)
    have hH_meas : H.measure = convM Ft.measure Gt.measure := cdfOfMeasure_measure_eq hIio
    have hH0 : ∀ x < -1 / 2, H x = 0 := fun x hx => by
      dsimp [H, cdfOfMeasure]
      have : (convM Ft.measure Gt.measure) (Set.Iic x) = 0 :=
        measure_mono_null (fun t ht => lt_of_le_of_lt ht hx) hIio
      rw [this]; simp
    have hH1 : ∀ x ≥ 1 / 2, H x = 1 := fun x hx => by
      dsimp [H, cdfOfMeasure]
      have htot : (convM Ft.measure Gt.measure) Set.univ = 1 := by
        rw [convM, Measure.map_apply measurable_add_prod MeasurableSet.univ,
            Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, hFt_univ, hGt_univ]; simp
      have hc : (convM Ft.measure Gt.measure) (Set.Iic x)ᶜ = 0 :=
        measure_mono_null (fun t ht => lt_of_le_of_lt hx (not_le.mp ht)) hIoi
      have hpart : (convM Ft.measure Gt.measure) (Set.Iic x) = 1 := by
        have := measure_add_measure_compl (μ := convM Ft.measure Gt.measure) (s := Set.Iic x) measurableSet_Iic
        rw [hc, add_zero, htot] at this; exact this
      rw [hpart]; simp
    have hHf : ∀ k : ℤ, k ≠ 0 → fourierM H.measure k = 0 := fun k hk => by
      rw [hH_meas, fourierM_convM]; exact hzero_int k hk
    have hH_eq := stieltjes_eq_lebesgue_of_fourier_zero hH0 hH1 hHf
    rw [← hH_meas]
    apply Measure.ext_of_Ioc
    intro u v huv
    rw [StieltjesFunction.measure_Ioc, Measure.restrict_apply measurableSet_Ioc]
    have hval : ∀ x, H x = max 0 (min 1 (x + 1 / 2)) := fun x => by
      rcases lt_or_ge x (-1 / 2) with h | h
      · rw [hH0 x h]; symm; rw [max_eq_left_iff]; exact le_trans (min_le_right _ _) (by linarith)
      · rcases le_or_gt x (1 / 2) with h2 | h2
        · rw [hH_eq x ⟨h, h2⟩]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        · rw [hH1 x (le_of_lt h2)]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [hval u, hval v]
    have hinter : Set.Ioc u v ∩ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) =
        Set.Ioc (max u (-1 / 2)) (min v (1 / 2)) ∪
        (if u < -1 / 2 ∧ -1 / 2 ≤ v then {(-1 / 2 : ℝ)} else ∅) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_union,
        Set.mem_singleton_iff]
      split_ifs with h
      · constructor
        · rintro ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩⟩
          rcases eq_or_lt_of_le h3' with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨max_lt h1' hlt, le_min h2' h4'⟩
        · rintro (⟨h1', h2'⟩ | rfl)
          · exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1', le_trans h2' (min_le_left _ _)⟩,
                   ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1'), le_trans h2' (min_le_right _ _)⟩⟩
          · exact ⟨⟨h.1, h.2⟩, ⟨le_refl _, by norm_num⟩⟩
      · simp only [Set.mem_empty_iff_false, or_false]
        constructor
        · rintro ⟨⟨h1', h2'⟩, ⟨h3', h4'⟩⟩
          have h3'' : -1 / 2 < x := by
            rcases eq_or_lt_of_le h3' with rfl | hlt
            · exfalso; exact h ⟨h1', h2'⟩
            · exact hlt
          exact ⟨max_lt h1' h3'', le_min h2' h4'⟩
        · rintro ⟨h1', h2'⟩
          exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1', le_trans h2' (min_le_left _ _)⟩,
                 ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1'), le_trans h2' (min_le_right _ _)⟩⟩
    rw [hinter]
    have hnull_pt : volume (if u < -1 / 2 ∧ -1 / 2 ≤ v then {(-1 / 2 : ℝ)} else ∅) = 0 := by
      split_ifs <;> simp
    have hadd_le : volume (Set.Ioc (max u (-1 / 2)) (min v (1 / 2)) ∪
        (if u < -1 / 2 ∧ -1 / 2 ≤ v then {(-1 / 2 : ℝ)} else ∅)) =
        volume (Set.Ioc (max u (-1 / 2)) (min v (1 / 2))) := by
      apply le_antisymm
      · exact le_trans (measure_union_le _ _) (by rw [hnull_pt, add_zero])
      · exact measure_mono Set.subset_union_left
    rw [hadd_le, Real.volume_Ioc]
    rcases le_or_gt (max u (-1 / 2)) (min v (1 / 2)) with hle | hgt
    · congr 1
      have hu_le : u ≤ 1 / 2 := le_trans (le_max_left _ _) (le_trans hle (min_le_right _ _))
      have hv_ge : -1 / 2 ≤ v := le_trans (le_max_right _ _) (le_trans hle (min_le_left _ _))
      have h1 : max 0 (min 1 (v + 1 / 2)) = min v (1 / 2) + 1 / 2 := by
        rcases le_or_gt v (1 / 2) with h | h
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left h]
        · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (le_of_lt h)]; ring
      have h2 : max 0 (min 1 (u + 1 / 2)) = max u (-1 / 2) + 1 / 2 := by
        rcases le_or_gt u (-1 / 2) with h | h
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right h]; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (le_of_lt h)]
      rw [h1, h2]; ring
    · have hle0 : min v (1 / 2) - max u (-1 / 2) ≤ 0 := by linarith
      have hlhs0 : max 0 (min 1 (v + 1 / 2)) - max 0 (min 1 (u + 1 / 2)) = 0 := by
        rcases lt_or_ge v (-1 / 2) with hv | hv
        · have hu : u < -1 / 2 := lt_trans huv hv
          rw [min_eq_right (by linarith), max_eq_left (by linarith),
              min_eq_right (by linarith), max_eq_left (by linarith), sub_self]
        · have hu : 1 / 2 < u := by
            by_contra hule; push Not at hule
            have : max u (-1 / 2) ≤ min v (1 / 2) := max_le (le_min (le_of_lt huv) hule) (le_min hv (by norm_num))
            linarith
          have hv2 : 1 / 2 < v := lt_trans hu huv
          rw [min_eq_left (by linarith), max_eq_right (by norm_num),
              min_eq_left (by linarith), max_eq_right (by norm_num), sub_self]
      rw [hlhs0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle0]
  exact ⟨hconv_t, hzero_int, hne_nonint, hconv_eq_vol⟩

set_option maxHeartbeats 800000 in
/-- Part 5b: Centered measures `Ft.measure` and `Gt.measure` are symmetric (`revM = id`)
and have real-valued Fourier transforms. -/
private lemma binary_centered_symm {F G : StieltjesFunction ℝ} {r_ν : ℝ}
    (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) :
    let a : ℝ := (1 - r_ν) / 2
    let b : ℝ := r_ν / 2
    let Ft := shiftStieltjes F a
    let Gt := shiftStieltjes G b
    revM Ft.measure = Ft.measure ∧ (∀ ξ : ℝ, (fourierM Ft.measure ξ).im = 0) ∧
    revM Gt.measure = Gt.measure ∧ (∀ ξ : ℝ, (fourierM Gt.measure ξ).im = 0) := by
  intro a b Ft Gt
  have hab : a + b = 1 / 2 := by dsimp [a, b]; ring
  have hFt0 : ∀ x < -a, Ft x = 0 := fun x hx => hF0 (x + a) (by linarith)
  have hFt1 : ∀ x ≥ a, Ft x = 1 := fun x hx => hF1 (x + a) (by dsimp [a] at *; linarith)
  have hGt0 : ∀ x < -b, Gt x = 0 := fun x hx => hG0 (x + b) (by linarith)
  have hGt1 : ∀ x ≥ b, Gt x = 1 := fun x hx => hG1 (x + b) (by dsimp [b] at *; linarith)
  obtain ⟨hFt_Iio, hFt_Ioi, hFt_univ, _⟩ := stieltjes_measure_support (by dsimp [a]; linarith : -a < a) (by norm_num) hFt0 hFt1
  obtain ⟨hGt_Iio, hGt_Ioi, hGt_univ, _⟩ := stieltjes_measure_support (by dsimp [b]; linarith : -b < b) (by norm_num) hGt0 hGt1
  have : IsFiniteMeasure Ft.measure := ⟨by rw [hFt_univ]; simp⟩
  have : IsFiniteMeasure Gt.measure := ⟨by rw [hGt_univ]; simp⟩
  obtain ⟨hconv_t, hzero_int, hne_nonint, _⟩ := binary_centered_props hr_lo hr_hi hF0 hF1 hG0 hG1 hconv
  have hFt_comp : Ft.measure (Set.Icc (-a) a)ᶜ = 0 := by
    have : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hFt_Iio hFt_Ioi
  have hGt_comp : Gt.measure (Set.Icc (-b) b)ᶜ = 0 := by
    have : (Set.Icc (-b) b)ᶜ = Set.Iio (-b) ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hGt_Iio hGt_Ioi
  have hFt_rev_comp : (revM Ft.measure) (Set.Icc (-a) a)ᶜ = 0 := by
    rw [revM, Measure.map_apply measurable_neg measurableSet_Icc.compl]
    have hpre : Neg.neg ⁻¹' (Set.Icc (-a) a)ᶜ = (Set.Icc (-a) a)ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
      constructor <;> (intro h ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩)
    rw [hpre]; exact hFt_comp
  have hGt_rev_comp : (revM Gt.measure) (Set.Icc (-b) b)ᶜ = 0 := by
    rw [revM, Measure.map_apply measurable_neg measurableSet_Icc.compl]
    have hpre : Neg.neg ⁻¹' (Set.Icc (-b) b)ᶜ = (Set.Icc (-b) b)ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
      constructor <;> (intro h ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩)
    rw [hpre]; exact hGt_comp
  -- Helper: approximate any ξ by non-nonzero-integer points
  have hex_nonint : ∀ ξ : ℝ, ∀ n : ℕ, ∃ t : ℝ, |t - ξ| < 1 / ((n : ℝ) + 1) ∧ ∀ k : ℤ, k ≠ 0 → t ≠ (k : ℝ) := by
    intro ξ n
    let t₁ := ξ + 1 / (2 * ((n : ℝ) + 1))
    let t₂ := ξ + 1 / (3 * ((n : ℝ) + 1))
    by_cases h1 : ∀ k : ℤ, k ≠ 0 → t₁ ≠ (k : ℝ)
    · exact ⟨t₁, by dsimp [t₁]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith), h1⟩
    · push Not at h1
      obtain ⟨k₁, _, hk₁⟩ := h1
      refine ⟨t₂, by dsimp [t₂]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith), fun k₂ _ hk₂ => ?_⟩
      have hdiff : ((k₁ - k₂ : ℤ) : ℝ) = 1 / (6 * ((n : ℝ) + 1)) := by
        push_cast; rw [← hk₁, ← hk₂]; dsimp [t₁, t₂]; field_simp; ring
      have hgt0 : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by rw [hdiff]; positivity
      have hlt1 : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by rw [hdiff, div_lt_one (by positivity)]; linarith
      have h0' : (0 : ℤ) < k₁ - k₂ := by exact_mod_cast hgt0
      have h1' : (1 : ℤ) ≤ k₁ - k₂ := by omega
      have h2' : (1 : ℝ) ≤ ((k₁ - k₂ : ℤ) : ℝ) := by exact_mod_cast h1'
      linarith
  have hsym_Ft : revM Ft.measure = Ft.measure ∧ ∀ ξ : ℝ, (fourierM Ft.measure ξ).im = 0 := by
    have : IsFiniteMeasure (revM Ft.measure) := by unfold revM; infer_instance
    have : IsFiniteMeasure (convM (revM Ft.measure) Gt.measure) := by unfold convM; infer_instance
    obtain ⟨hIio, hIoi⟩ := convM_supp_half hab (revM Ft.measure) Gt.measure hFt_rev_comp hGt_comp
    let H := cdfOfMeasure (convM (revM Ft.measure) Gt.measure)
    have hH_meas := cdfOfMeasure_measure_eq hIio
    have hH0 : ∀ x < -1 / 2, H x = 0 := fun x hx => by
      dsimp [H, cdfOfMeasure]
      rw [measure_mono_null (fun t ht => lt_of_le_of_lt ht hx) hIio]; simp
    have hH1 : ∀ x ≥ 1 / 2, H x = 1 := fun x hx => by
      dsimp [H, cdfOfMeasure]
      have htot : (convM (revM Ft.measure) Gt.measure) Set.univ = 1 := by
        rw [convM, Measure.map_apply measurable_add_prod MeasurableSet.univ,
            Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, revM, Measure.map_apply measurable_neg MeasurableSet.univ,
            Set.preimage_univ, hFt_univ, hGt_univ]; simp
      have hc : (convM (revM Ft.measure) Gt.measure) (Set.Iic x)ᶜ = 0 :=
        measure_mono_null (fun t ht => lt_of_le_of_lt hx (not_le.mp ht)) hIoi
      have hpart : (convM (revM Ft.measure) Gt.measure) (Set.Iic x) = 1 := by
        have := measure_add_measure_compl (μ := convM (revM Ft.measure) Gt.measure) (s := Set.Iic x) measurableSet_Iic
        rw [hc, add_zero, htot] at this; exact this
      rw [hpart]; simp
    have hHf : ∀ k : ℤ, k ≠ 0 → fourierM H.measure k = 0 := fun k hk => by
      rw [hH_meas, fourierM_convM, fourierM_revM]
      rcases mul_eq_zero.mp (hzero_int k hk) with h1 | h2
      · rw [h1, map_zero, zero_mul]
      · rw [h2, mul_zero]
    have hH_eq := stieltjes_eq_lebesgue_of_fourier_zero hH0 hH1 hHf
    have hf_rev_eq : ∀ ξ : ℝ, fourierM (revM Ft.measure) ξ * fourierM Gt.measure ξ =
        fourierM Ft.measure ξ * fourierM Gt.measure ξ := by
      intro ξ
      rw [← fourierM_convM, ← hH_meas, fourierM_stieltjes_ibp (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num) hH0 hH1 ξ,
          hconv_t ξ]
      have hcongr : ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (H y : ℂ) =
          ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * ((y + 1 / 2 : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hy
        rw [hH_eq y hy]
      rw [hcongr]
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp; norm_num
      · let α : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
        have hderiv : ∀ y ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)) * ((t + 1 / 2 : ℝ) : ℂ))
              (α * Complex.exp (α * (y : ℂ)) * ((y + 1 / 2 : ℝ) : ℂ) + Complex.exp (α * (y : ℂ))) y := by
          intro y _
          have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α y := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul α
          have htx : HasDerivAt (fun t : ℝ => ((t + 1 / 2 : ℝ) : ℂ)) 1 y := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((1 / 2 : ℝ) : ℂ)
          exact (hlin.cexp.mul htx).congr_deriv (by ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hftc
        have hmul_c : ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), α * Complex.exp (α * (y : ℂ)) * ((y + 1 / 2 : ℝ) : ℂ) =
            α * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (α * (y : ℂ)) * ((y + 1 / 2 : ℝ) : ℂ) := by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
        rw [hmul_c] at hftc
        have heval_rhs : Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) * (((1 / 2 : ℝ) + 1 / 2 : ℝ) : ℂ) -
            Complex.exp (α * ((-1 / 2 : ℝ) : ℂ)) * (((-1 / 2 : ℝ) + 1 / 2 : ℝ) : ℂ) =
            Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) := by norm_num
        rw [heval_rhs] at hftc
        have hgoal : (1 : ℂ) * Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) + (-α) *
            ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (α * (y : ℂ)) * ((y + 1 / 2 : ℝ) : ℂ) =
            ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (α * (y : ℂ)) := by linear_combination -hftc
        simpa [α, neg_mul] using hgoal
    have hconj_eq : ∀ ξ : ℝ, starRingEnd ℂ (fourierM Ft.measure ξ) = fourierM Ft.measure ξ := by
      have hdense : ∀ ξ : ℝ, (∀ k : ℤ, k ≠ 0 → ξ ≠ (k : ℝ)) →
          starRingEnd ℂ (fourierM Ft.measure ξ) = fourierM Ft.measure ξ := fun ξ hξ => by
        have hne := right_ne_zero_of_mul (hne_nonint ξ hξ)
        have h := hf_rev_eq ξ
        rw [fourierM_revM] at h
        exact mul_right_cancel₀ hne h
      have hcont_F : Continuous (fourierM Ft.measure) := by
        unfold fourierM
        refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · intro ξ; exact (by fun_prop : Continuous _).aestronglyMeasurable
        · intro ξ; refine Eventually.of_forall fun x => ?_
          have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        · refine Eventually.of_forall fun x => by fun_prop
      intro ξ
      let tn : ℕ → ℝ := fun n => Classical.choose (hex_nonint ξ n)
      have htn_lim : Tendsto tn atTop (nhds ξ) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        have h1 := (Classical.choose_spec (hex_nonint ξ n)).1
        rw [Real.dist_eq]
        have h2 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          have := (div_lt_iff₀ hε).mp this; nlinarith
        linarith
      have h1 : Tendsto (fun n => starRingEnd ℂ (fourierM Ft.measure (tn n))) atTop
          (nhds (starRingEnd ℂ (fourierM Ft.measure ξ))) :=
        (Complex.continuous_conj.comp hcont_F).tendsto ξ |>.comp htn_lim
      have h2 : Tendsto (fun n => fourierM Ft.measure (tn n)) atTop (nhds (fourierM Ft.measure ξ)) :=
        hcont_F.tendsto ξ |>.comp htn_lim
      have heq_n : ∀ n, starRingEnd ℂ (fourierM Ft.measure (tn n)) = fourierM Ft.measure (tn n) :=
        fun n => hdense (tn n) (Classical.choose_spec (hex_nonint ξ n)).2
      exact tendsto_nhds_unique (h1.congr heq_n) h2
    have hrev_eq : revM Ft.measure = Ft.measure := by
      have hrev_Iio : (revM Ft.measure) (Set.Iio (-a)) = 0 :=
        measure_mono_null (show Set.Iio (-a) ⊆ (Set.Icc (-a) a)ᶜ from fun x hx hmem => by linarith [Set.mem_Iio.mp hx, hmem.1]) hFt_rev_comp
      have hrev_Ioi : (revM Ft.measure) (Set.Ioi a) = 0 :=
        measure_mono_null (show Set.Ioi a ⊆ (Set.Icc (-a) a)ᶜ from fun x hx hmem => by linarith [Set.mem_Ioi.mp hx, hmem.2]) hFt_rev_comp
      let F_rev := cdfOfMeasure (revM Ft.measure)
      have hFrev_meas := cdfOfMeasure_measure_eq hrev_Iio
      have hFrev0 : ∀ x < -a, F_rev x = 0 := fun x hx => by
        dsimp [F_rev, cdfOfMeasure]
        rw [measure_mono_null (fun t ht => lt_of_le_of_lt ht hx) hrev_Iio]; simp
      have hFrev1 : ∀ x ≥ a, F_rev x = 1 := fun x hx => by
        dsimp [F_rev, cdfOfMeasure]
        have htot : (revM Ft.measure) Set.univ = 1 := by
          rw [revM, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, hFt_univ]; simp
        have hc : (revM Ft.measure) (Set.Iic x)ᶜ = 0 :=
          measure_mono_null (fun t ht => lt_of_le_of_lt hx (not_le.mp ht)) hrev_Ioi
        have hpart : (revM Ft.measure) (Set.Iic x) = 1 := by
          have := measure_add_measure_compl (μ := revM Ft.measure) (s := Set.Iic x) measurableSet_Iic
          rw [hc, add_zero, htot] at this; exact this
        rw [hpart]; simp
      have hcdf_eq := stieltjes_eq_of_fourier_int_eq (by dsimp [a]; linarith : 0 < a) (by dsimp [a]; linarith : a < 1 / 2)
        hFrev0 hFrev1 hFt0 hFt1 fun k => by rw [hFrev_meas, fourierM_revM, hconj_eq]
      rw [← hFrev_meas]
      have hst_eq : F_rev = Ft := by ext x; exact hcdf_eq x
      change F_rev.measure = Ft.measure
      rw [hst_eq]
    refine ⟨hrev_eq, fun ξ => ?_⟩
    have h := congrArg Complex.im (hconj_eq ξ)
    simp at h; linarith
  have hGt_real : ∀ ξ : ℝ, (fourierM Gt.measure ξ).im = 0 := by
    have hconj_G : ∀ ξ : ℝ, starRingEnd ℂ (fourierM Gt.measure ξ) = fourierM Gt.measure ξ := by
      have hdense : ∀ ξ : ℝ, (∀ k : ℤ, k ≠ 0 → ξ ≠ (k : ℝ)) →
          starRingEnd ℂ (fourierM Gt.measure ξ) = fourierM Gt.measure ξ := fun ξ hξ => by
        have hF_ne := left_ne_zero_of_mul (hne_nonint ξ hξ)
        have hprod_real : starRingEnd ℂ (fourierM Ft.measure ξ * fourierM Gt.measure ξ) =
            fourierM Ft.measure ξ * fourierM Gt.measure ξ := by
          rw [hconv_t ξ, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
              ← integral_conj]
          simp_rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
          have hcomp := intervalIntegral.integral_comp_neg
            (fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))))
            (a := -1 / 2) (b := 1 / 2)
          have h1 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
          have h2 : -(1 / 2 : ℝ) = -1 / 2 := by ring
          rw [h1, h2] at hcomp
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
        rw [map_mul] at hprod_real
        have hF_conj : starRingEnd ℂ (fourierM Ft.measure ξ) = fourierM Ft.measure ξ :=
          Complex.conj_eq_iff_im.mpr (hsym_Ft.2 ξ)
        rw [hF_conj] at hprod_real
        exact mul_left_cancel₀ hF_ne hprod_real
      have hcont_G : Continuous (fourierM Gt.measure) := by
        unfold fourierM
        refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · intro ξ; exact (by fun_prop : Continuous _).aestronglyMeasurable
        · intro ξ; refine Eventually.of_forall fun x => ?_
          have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        · refine Eventually.of_forall fun x => by fun_prop
      intro ξ
      let tn : ℕ → ℝ := fun n => Classical.choose (hex_nonint ξ n)
      have htn_lim : Tendsto tn atTop (nhds ξ) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 := (Classical.choose_spec (hex_nonint ξ n)).1
        have h2 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          have := (div_lt_iff₀ hε).mp this; nlinarith
        linarith
      have h1 : Tendsto (fun n => starRingEnd ℂ (fourierM Gt.measure (tn n))) atTop
          (nhds (starRingEnd ℂ (fourierM Gt.measure ξ))) :=
        (Complex.continuous_conj.comp hcont_G).tendsto ξ |>.comp htn_lim
      have h2 : Tendsto (fun n => fourierM Gt.measure (tn n)) atTop (nhds (fourierM Gt.measure ξ)) :=
        hcont_G.tendsto ξ |>.comp htn_lim
      have heq_n : ∀ n, starRingEnd ℂ (fourierM Gt.measure (tn n)) = fourierM Gt.measure (tn n) :=
        fun n => hdense (tn n) (Classical.choose_spec (hex_nonint ξ n)).2
      exact tendsto_nhds_unique (h1.congr heq_n) h2
    intro ξ
    have h := congrArg Complex.im (hconj_G ξ)
    simp at h; linarith
  have hsym_Gt : revM Gt.measure = Gt.measure := by
    have : IsFiniteMeasure (revM Gt.measure) := by unfold revM; infer_instance
    have hrev_Iio : (revM Gt.measure) (Set.Iio (-b)) = 0 :=
      measure_mono_null (show Set.Iio (-b) ⊆ (Set.Icc (-b) b)ᶜ from fun x hx hmem => by linarith [Set.mem_Iio.mp hx, hmem.1]) hGt_rev_comp
    have hrev_Ioi : (revM Gt.measure) (Set.Ioi b) = 0 :=
      measure_mono_null (show Set.Ioi b ⊆ (Set.Icc (-b) b)ᶜ from fun x hx hmem => by linarith [Set.mem_Ioi.mp hx, hmem.2]) hGt_rev_comp
    let G_rev := cdfOfMeasure (revM Gt.measure)
    have hGrev_meas := cdfOfMeasure_measure_eq hrev_Iio
    have hGrev0 : ∀ x < -b, G_rev x = 0 := fun x hx => by
      dsimp [G_rev, cdfOfMeasure]; rw [measure_mono_null (fun t ht => lt_of_le_of_lt ht hx) hrev_Iio]; simp
    have hGrev1 : ∀ x ≥ b, G_rev x = 1 := fun x hx => by
      dsimp [G_rev, cdfOfMeasure]
      have htot : (revM Gt.measure) Set.univ = 1 := by
        rw [revM, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, hGt_univ]; simp
      have hc : (revM Gt.measure) (Set.Iic x)ᶜ = 0 :=
        measure_mono_null (fun t ht => lt_of_le_of_lt hx (not_le.mp ht)) hrev_Ioi
      have hpart : (revM Gt.measure) (Set.Iic x) = 1 := by
        have := measure_add_measure_compl (μ := revM Gt.measure) (s := Set.Iic x) measurableSet_Iic
        rw [hc, add_zero, htot] at this; exact this
      rw [hpart]; simp
    have hcdf_eq := stieltjes_eq_of_fourier_int_eq (by dsimp [b]; linarith : 0 < b) (by dsimp [b]; linarith : b < 1 / 2)
      hGrev0 hGrev1 hGt0 hGt1 fun k => by
        rw [hGrev_meas, fourierM_revM, Complex.conj_eq_iff_im.mpr (hGt_real k)]
    rw [← hGrev_meas]
    have hst_eq : G_rev = Gt := by ext x; exact hcdf_eq x
    change G_rev.measure = Gt.measure
    rw [hst_eq]
  exact ⟨hsym_Ft.1, hsym_Ft.2, hsym_Gt, hGt_real⟩

set_option maxHeartbeats 800000 in
/-- Part 5c: `Gt̂(1) ≠ 0` and `Gt̂(2) = 0 ∨ Gt̂(3) = 0` via the explicit trigonometric barrier. -/
private lemma binary_Gt_one_ne_and_two_or_three_zero {F G : StieltjesFunction ℝ} {r_ν : ℝ}
    (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1) (hF_lt : ∀ x < 1 - r_ν, F x < 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) :
    let Gt := shiftStieltjes G (r_ν / 2)
    fourierM Gt.measure 1 ≠ 0 ∧ (fourierM Gt.measure 2 = 0 ∨ fourierM Gt.measure 3 = 0) := by
  intro Gt
  let a : ℝ := (1 - r_ν) / 2
  let b : ℝ := r_ν / 2
  let Ft := shiftStieltjes F a
  have ha_lo : 5 / 16 < a := by dsimp [a]; linarith
  have ha_hi : a < 3 / 8 := by dsimp [a]; linarith
  have hb_lo : 1 / 8 < b := by dsimp [b]; linarith
  have hb_hi : b < 3 / 16 := by dsimp [b]; linarith
  have hFt0 : ∀ x < -a, Ft x = 0 := fun x hx => hF0 (x + a) (by linarith)
  have hFt1 : ∀ x ≥ a, Ft x = 1 := fun x hx => hF1 (x + a) (by dsimp [a] at *; linarith)
  have hGt0 : ∀ x < -b, Gt x = 0 := fun x hx => hG0 (x + b) (by linarith)
  have hGt1 : ∀ x ≥ b, Gt x = 1 := fun x hx => hG1 (x + b) (by dsimp [b] at *; linarith)
  obtain ⟨hFt_Iio, hFt_Ioi, hFt_univ, _⟩ := stieltjes_measure_support (by linarith : -a < a) (by norm_num) hFt0 hFt1
  obtain ⟨hGt_Iio, hGt_Ioi, hGt_univ, _⟩ := stieltjes_measure_support (by linarith : -b < b) (by norm_num) hGt0 hGt1
  have : IsFiniteMeasure Ft.measure := ⟨by rw [hFt_univ]; simp⟩
  have : IsFiniteMeasure Gt.measure := ⟨by rw [hGt_univ]; simp⟩
  have hFt_comp : Ft.measure (Set.Icc (-a) a)ᶜ = 0 := by
    have : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hFt_Iio hFt_Ioi
  have hGt_comp : Gt.measure (Set.Icc (-b) b)ᶜ = 0 := by
    have : (Set.Icc (-b) b)ᶜ = Set.Iio (-b) ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hGt_Iio hGt_Ioi
  obtain ⟨_, hzero_int, _, _⟩ := binary_centered_props hr_lo hr_hi hF0 hF1 hG0 hG1 hconv
  have hGt1_ne : fourierM Gt.measure 1 ≠ 0 := by
    intro h0
    have hre : ∫ x, Real.cos (2 * Real.pi * x) ∂Gt.measure = 0 := by
      have h := congrArg Complex.re h0
      unfold fourierM at h
      rw [complex_re_integral (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          have hrew : -(2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]))] at h
      have heq : ∀ x : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ)))).re =
          Real.cos (2 * Real.pi * x) := by
        intro x
        have hrew : -(2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ)) =
            ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp_rw [heq, Complex.zero_re] at h; exact h
    have hcos_pos : 0 < Real.cos (3 * Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hge : Real.cos (3 * Real.pi / 8) ≤ ∫ x, Real.cos (2 * Real.pi * x) ∂Gt.measure := by
      have hmem_ae : ∀ᵐ x ∂Gt.measure, x ∈ Set.Icc (-b) b := by rw [ae_iff]; exact hGt_comp
      have hae : ∀ᵐ x ∂Gt.measure, Real.cos (3 * Real.pi / 8) ≤ Real.cos (2 * Real.pi * x) := by
        filter_upwards [hmem_ae] with x hx
        have hle : |2 * Real.pi * x| ≤ 3 * Real.pi / 8 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hax : |x| ≤ b := abs_le.mpr ⟨hx.1, hx.2⟩
          nlinarith [Real.pi_pos, hb_hi]
        rw [← Real.cos_abs (2 * Real.pi * x)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) hle
      calc Real.cos (3 * Real.pi / 8)
          = ∫ _x, Real.cos (3 * Real.pi / 8) ∂Gt.measure := by
            simp [Measure.real_def, hGt_univ]
        _ ≤ ∫ x, Real.cos (2 * Real.pi * x) ∂Gt.measure :=
            integral_mono_ae (integrable_const _) (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
              (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)) hae
    linarith
  have hGt23 : fourierM Gt.measure 2 = 0 ∨ fourierM Gt.measure 3 = 0 := by
    by_contra hnot; push Not at hnot
    have hF1_0 : fourierM Ft.measure 1 = 0 := (mul_eq_zero.mp (hzero_int 1 (by norm_num))).resolve_right hGt1_ne
    have hF2_0 : fourierM Ft.measure 2 = 0 := (mul_eq_zero.mp (hzero_int 2 (by norm_num))).resolve_right hnot.1
    have hF3_0 : fourierM Ft.measure 3 = 0 := (mul_eq_zero.mp (hzero_int 3 (by norm_num))).resolve_right hnot.2
    have hcos_int : ∀ k : ℕ, k ∈ ({1, 2, 3} : Finset ℕ) → ∫ x, Real.cos (2 * Real.pi * (k : ℝ) * x) ∂Ft.measure = 0 := by
      intro k hk
      have hFk : fourierM Ft.measure (k : ℝ) = 0 := by
        fin_cases hk
        · exact hF1_0
        · exact hF2_0
        · exact hF3_0
      have h := congrArg Complex.re hFk
      unfold fourierM at h
      rw [complex_re_integral (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          have hrew : -(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]))] at h
      have heq : ∀ x : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)))).re =
          Real.cos (2 * Real.pi * (k : ℝ) * x) := by
        intro x
        have hrew : -(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)) =
            ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp_rw [heq, Complex.zero_re] at h; exact h
    let P : ℝ → ℝ := fun x => (Real.cos (2 * Real.pi * x) + 1 / Real.sqrt 2) *
      (Real.cos (2 * Real.pi * x) - 1 / Real.sqrt 2) ^ 2
    have hP_trig : ∀ x : ℝ, P x =
        (1 / 4) * Real.cos (2 * Real.pi * 3 * x) -
        (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * 2 * x) +
        (1 / 4) * Real.cos (2 * Real.pi * 1 * x) := by
      intro x
      have h2 : Real.cos (2 * Real.pi * 2 * x) = 2 * (Real.cos (2 * Real.pi * x)) ^ 2 - 1 := by
        have := Real.cos_two_mul (2 * Real.pi * x)
        simpa [show 2 * (2 * Real.pi * x) = 2 * Real.pi * 2 * x by ring] using this
      have h3 : Real.cos (2 * Real.pi * 3 * x) = 4 * (Real.cos (2 * Real.pi * x)) ^ 3 - 3 * Real.cos (2 * Real.pi * x) := by
        have := Real.cos_three_mul (2 * Real.pi * x)
        simpa [show 3 * (2 * Real.pi * x) = 2 * Real.pi * 3 * x by ring] using this
      have h1 : Real.cos (2 * Real.pi * 1 * x) = Real.cos (2 * Real.pi * x) := by ring_nf
      rw [h3, h2, h1]
      dsimp [P]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2]
      have hinv3 : (1 / Real.sqrt 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
        rw [pow_succ, hinv2]; ring
      calc (Real.cos (2 * Real.pi * x) + 1 / Real.sqrt 2) * (Real.cos (2 * Real.pi * x) - 1 / Real.sqrt 2) ^ 2
          = Real.cos (2 * Real.pi * x) ^ 3 - (1 / Real.sqrt 2) * Real.cos (2 * Real.pi * x) ^ 2 -
            (1 / Real.sqrt 2) ^ 2 * Real.cos (2 * Real.pi * x) + (1 / Real.sqrt 2) ^ 3 := by ring
        _ = Real.cos (2 * Real.pi * x) ^ 3 - (1 / Real.sqrt 2) * Real.cos (2 * Real.pi * x) ^ 2 -
            (1 / 2) * Real.cos (2 * Real.pi * x) + 1 / (2 * Real.sqrt 2) := by rw [hinv2, hinv3]
        _ = _ := by ring
    have hP_int_zero : ∫ x, P x ∂Ft.measure = 0 := by
      simp_rw [hP_trig]
      have hi : ∀ c : ℝ, Integrable (fun x => Real.cos (2 * Real.pi * c * x)) Ft.measure := fun c =>
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hi3 : Integrable (fun x => (1 / 4 : ℝ) * Real.cos (2 * Real.pi * 3 * x)) Ft.measure := (hi 3).const_mul _
      have hi2 : Integrable (fun x => (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * 2 * x)) Ft.measure := (hi 2).const_mul _
      have hi1 : Integrable (fun x => (1 / 4 : ℝ) * Real.cos (2 * Real.pi * 1 * x)) Ft.measure := (hi 1).const_mul _
      have hi32 : Integrable (fun x => (1 / 4 : ℝ) * Real.cos (2 * Real.pi * 3 * x) -
          (1 / (2 * Real.sqrt 2)) * Real.cos (2 * Real.pi * 2 * x)) Ft.measure := hi3.sub hi2
      have hc3 : ∫ x, Real.cos (2 * Real.pi * 3 * x) ∂Ft.measure = 0 := by
        simpa only [Nat.cast_ofNat] using hcos_int 3 (by simp)
      have hc2 : ∫ x, Real.cos (2 * Real.pi * 2 * x) ∂Ft.measure = 0 := by
        simpa only [Nat.cast_ofNat] using hcos_int 2 (by simp)
      have hc1 : ∫ x, Real.cos (2 * Real.pi * 1 * x) ∂Ft.measure = 0 := by
        simpa only [Nat.cast_one] using hcos_int 1 (by simp)
      rw [integral_add hi32 hi1, integral_sub hi3 hi2,
          integral_const_mul, integral_const_mul, integral_const_mul, hc3, hc2, hc1]
      ring
    have hP_nn : ∀ x ∈ Set.Icc (-a) a, 0 ≤ P x := by
      intro x hx
      dsimp [P]
      have hcos_ge : -(1 / Real.sqrt 2) ≤ Real.cos (2 * Real.pi * x) := by
        have hle : |2 * Real.pi * x| ≤ 3 * Real.pi / 4 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hax : |x| ≤ a := abs_le.mpr ⟨hx.1, hx.2⟩
          nlinarith [Real.pi_pos, ha_hi]
        have hcos34 : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
          have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
          have hs2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]
        rw [← hcos34, ← Real.cos_abs (2 * Real.pi * x)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) hle
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hP_pos_tail : 0 < (Real.cos (2 * Real.pi * a) + 1 / Real.sqrt 2) * (1 / 2) := by
      have hcos_gt : -(1 / Real.sqrt 2) < Real.cos (2 * Real.pi * a) := by
        have hcos34 : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
          have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
          have hs2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]
        rw [← hcos34]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    have htail_pos : 0 < (Ft.measure (Set.Ioc (1 / 4 : ℝ) a)).toReal := by
      rw [StieltjesFunction.measure_Ioc, hFt1 a (le_refl a)]
      have hlt1 : Ft (1 / 4 : ℝ) < 1 := hF_lt (1 / 4 + a) (by dsimp [a]; linarith)
      rw [ENNReal.toReal_ofReal (by linarith)]; linarith
    have hP_ge_tail : ((Real.cos (2 * Real.pi * a) + 1 / Real.sqrt 2) * (1 / 2)) *
        (Ft.measure (Set.Ioc (1 / 4 : ℝ) a)).toReal ≤ ∫ x, P x ∂Ft.measure := by
      have hP_int : Integrable P Ft.measure :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 8
          (Eventually.of_forall fun x => by
            dsimp [P]; rw [abs_mul, abs_pow]
            have hc := Real.abs_cos_le_one (2 * Real.pi * x)
            have hs : 0 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 1 := ⟨by positivity, by
              rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)⟩
            have h1' : |Real.cos (2 * Real.pi * x) + 1 / Real.sqrt 2| ≤ 2 := by
              calc _ ≤ |Real.cos (2 * Real.pi * x)| + |1 / Real.sqrt 2| := abs_add_le _ _
                _ ≤ 1 + 1 := by rw [abs_of_pos hs.1]; linarith
                _ = 2 := by norm_num
            have h2' : |Real.cos (2 * Real.pi * x) - 1 / Real.sqrt 2| ≤ 2 := by
              calc _ ≤ |Real.cos (2 * Real.pi * x)| + |1 / Real.sqrt 2| := abs_sub _ _
                _ ≤ 1 + 1 := by rw [abs_of_pos hs.1]; linarith
                _ = 2 := by norm_num
            nlinarith [abs_nonneg (Real.cos (2 * Real.pi * x) + 1 / Real.sqrt 2),
                       abs_nonneg (Real.cos (2 * Real.pi * x) - 1 / Real.sqrt 2)])
      have h1' : ∫ x in Set.Ioc (1 / 4 : ℝ) a, P x ∂Ft.measure ≤ ∫ x, P x ∂Ft.measure := by
        have hμ_eq : Ft.measure.restrict (Set.Icc (-a) a) = Ft.measure :=
          Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hFt_comp)
        calc ∫ x in Set.Ioc (1 / 4 : ℝ) a, P x ∂Ft.measure
            ≤ ∫ x in Set.Icc (-a) a, P x ∂Ft.measure := by
              refine setIntegral_mono_set hP_int.integrableOn ?_ ?_
              · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
                exact hP_nn x hx
              · exact Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩
          _ = ∫ x, P x ∂Ft.measure := by rw [hμ_eq]
      have h2' : ((Real.cos (2 * Real.pi * a) + 1 / Real.sqrt 2) * (1 / 2)) *
          (Ft.measure (Set.Ioc (1 / 4 : ℝ) a)).toReal ≤ ∫ x in Set.Ioc (1 / 4 : ℝ) a, P x ∂Ft.measure := by
        calc _ = ∫ _x in Set.Ioc (1 / 4 : ℝ) a, ((Real.cos (2 * Real.pi * a) + 1 / Real.sqrt 2) * (1 / 2)) ∂Ft.measure := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Set.Ioc (1 / 4 : ℝ) a, P x ∂Ft.measure := by
              refine setIntegral_mono_on (integrable_const _).integrableOn
                hP_int.integrableOn measurableSet_Ioc fun x hx => ?_
              dsimp [P]
              have hc_le0 : Real.cos (2 * Real.pi * x) ≤ 0 := by
                have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
                rw [← hcos_pi2]
                exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
              have hc_ge : Real.cos (2 * Real.pi * a) ≤ Real.cos (2 * Real.pi * x) :=
                Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hx.1, Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos])
              have hsq_ge : 1 / 2 ≤ (Real.cos (2 * Real.pi * x) - 1 / Real.sqrt 2) ^ 2 := by
                have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
                nlinarith [show 0 < 1 / Real.sqrt 2 by positivity, hs2]
              exact mul_le_mul (by linarith) hsq_ge (by norm_num) (by linarith [hP_pos_tail])
      linarith
    linarith [mul_pos hP_pos_tail htail_pos]
  exact ⟨hGt1_ne, hGt23⟩

set_option maxHeartbeats 1200000 in
/-- Part 5d: Rule out `Gt̂(2) ≠ 0 ∧ Gt̂(3) = 0` via pure measure-sum `λ₁ + λ₂ = L_{[-1/2, 1/2]}`
and the `κ < 8/5` upper ratio bound, concluding `Gt̂(2) = 0`. -/
private lemma binary_Gt_two_zero {F G : StieltjesFunction ℝ} {r_ν κ : ℝ}
    (hκ : κ < 8 / 5) (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1) (hF_lt : ∀ x < 1 - r_ν, F x < 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))))
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t * G t ≤ κ * t) :
    fourierM (shiftStieltjes G (r_ν / 2)).measure 2 = 0 := by
  let a : ℝ := (1 - r_ν) / 2
  let b : ℝ := r_ν / 2
  let Ft := shiftStieltjes F a
  let Gt := shiftStieltjes G b
  have ha_lo : 5 / 16 < a := by dsimp [a]; linarith
  have ha_hi : a < 3 / 8 := by dsimp [a]; linarith
  have hb_lo : 1 / 8 < b := by dsimp [b]; linarith
  have hb_hi : b < 3 / 16 := by dsimp [b]; linarith
  have hab : a + b = 1 / 2 := by dsimp [a, b]; ring
  have hF1' : ∀ x ≥ 1, F x = 1 := fun x hx => hF1 x (by linarith)
  have hFt0 : ∀ x < -a, Ft x = 0 := fun x hx => hF0 (x + a) (by linarith)
  have hFt1 : ∀ x ≥ a, Ft x = 1 := fun x hx => hF1 (x + a) (by dsimp [a] at *; linarith)
  have hGt0 : ∀ x < -b, Gt x = 0 := fun x hx => hG0 (x + b) (by linarith)
  have hGt1 : ∀ x ≥ b, Gt x = 1 := fun x hx => hG1 (x + b) (by dsimp [b] at *; linarith)
  obtain ⟨hFt_Iio, hFt_Ioi, hFt_univ, _⟩ := stieltjes_measure_support (by linarith : -a < a) (by norm_num) hFt0 hFt1
  obtain ⟨hGt_Iio, hGt_Ioi, hGt_univ, _⟩ := stieltjes_measure_support (by linarith : -b < b) (by norm_num) hGt0 hGt1
  have : IsFiniteMeasure Ft.measure := ⟨by rw [hFt_univ]; simp⟩
  have : IsFiniteMeasure Gt.measure := ⟨by rw [hGt_univ]; simp⟩
  have hFt_comp : Ft.measure (Set.Icc (-a) a)ᶜ = 0 := by
    have : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hFt_Iio hFt_Ioi
  have hGt_comp : Gt.measure (Set.Icc (-b) b)ᶜ = 0 := by
    have : (Set.Icc (-b) b)ᶜ = Set.Iio (-b) ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hGt_Iio hGt_Ioi
  obtain ⟨_, hzero_int, _, hconv_eq_vol⟩ := binary_centered_props hr_lo hr_hi hF0 hF1 hG0 hG1 hconv
  obtain ⟨hGt1_ne, hGt23⟩ := binary_Gt_one_ne_and_two_or_three_zero hr_lo hr_hi hF0 hF1 hF_lt hG0 hG1 hconv
  rcases hGt23 with h2 | h3
  · exact h2
  · by_contra h2ne
    have hF1_0 : fourierM Ft.measure 1 = 0 := (mul_eq_zero.mp (hzero_int 1 (by norm_num))).resolve_right hGt1_ne
    have hF2_0 : fourierM Ft.measure 2 = 0 := (mul_eq_zero.mp (hzero_int 2 (by norm_num))).resolve_right h2ne
    have hb_le_sixth : b ≤ 1 / 6 := by
      by_contra hb_gt; push Not at hb_gt
      have ha_lt_third : a < 1 / 3 := by linarith
      have hcos12 : ∫ x, (Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) ∂Ft.measure = 0 := by
        have hci : ∀ k : ℕ, (k = 1 ∨ k = 2) → ∫ x, Real.cos (2 * Real.pi * (k : ℝ) * x) ∂Ft.measure = 0 := by
          intro k hk
          have hFk : fourierM Ft.measure (k : ℝ) = 0 := by
            rcases hk with rfl | rfl
            · simpa using hF1_0
            · simpa using hF2_0
          have h := congrArg Complex.re hFk
          unfold fourierM at h
          rw [complex_re_integral (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
            have hrew : -(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]))] at h
          have heq : ∀ x : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)))).re =
              Real.cos (2 * Real.pi * (k : ℝ) * x) := fun x => by
            have hrew : -(2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (x : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          simp_rw [heq, Complex.zero_re] at h; exact h
        have hi1 : Integrable (fun x => Real.cos (2 * Real.pi * x)) Ft.measure :=
          Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        have hi2 : Integrable (fun x => Real.cos (4 * Real.pi * x)) Ft.measure :=
          Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        rw [integral_sub hi1 hi2]
        have h1 : ∫ x, Real.cos (2 * Real.pi * x) ∂Ft.measure = 0 := by
          have := hci 1 (Or.inl rfl); simpa [Nat.cast_one, mul_one] using this
        have h2 : ∫ x, Real.cos (4 * Real.pi * x) ∂Ft.measure = 0 := by
          have := hci 2 (Or.inr rfl)
          have heq : (fun x : ℝ => Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * x)) =
              (fun x : ℝ => Real.cos (4 * Real.pi * x)) := by ext x; push_cast; ring_nf
          rwa [heq] at this
        linarith
      have hident : ∀ x, Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x) =
          2 * Real.sin (3 * Real.pi * x) * Real.sin (Real.pi * x) := fun x => by
        have := Real.cos_sub_cos (2 * Real.pi * x) (4 * Real.pi * x)
        have h1 : (2 * Real.pi * x + 4 * Real.pi * x) / 2 = 3 * Real.pi * x := by ring
        have h2 : (2 * Real.pi * x - 4 * Real.pi * x) / 2 = -(Real.pi * x) := by ring
        rw [h1, h2, Real.sin_neg] at this; linarith
      have hnn : ∀ x ∈ Set.Icc (-a) a, 0 ≤ Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x) := by
        intro x hx; rw [hident]
        rcases le_or_gt 0 x with h0 | h0
        · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos])))
            (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos]))
        · have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 3 * Real.pi * (-x)) (by nlinarith [Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
          have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * (-x)) (by nlinarith [Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
          have hs1 : Real.sin (3 * Real.pi * x) = -Real.sin (3 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
          have hs2 : Real.sin (Real.pi * x) = -Real.sin (Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
          rw [hs1, hs2]; nlinarith
      have hc_pos : 0 < 2 * Real.sin (3 * Real.pi * a) * Real.sin (Real.pi / 4) := by
        have hs1 : 0 < Real.sin (3 * Real.pi * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hs2 : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        positivity
      have htail_pos : 0 < (Ft.measure (Set.Ioc (1 / 4 : ℝ) a)).toReal := by
        rw [StieltjesFunction.measure_Ioc, hFt1 a (le_refl a)]
        have hlt1 : Ft (1 / 4 : ℝ) < 1 := hF_lt (1 / 4 + a) (by dsimp [a]; linarith)
        rw [ENNReal.toReal_ofReal (by linarith)]; linarith
      have hge_tail : (2 * Real.sin (3 * Real.pi * a) * Real.sin (Real.pi / 4)) *
          (Ft.measure (Set.Ioc (1 / 4 : ℝ) a)).toReal ≤
          ∫ x, (Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) ∂Ft.measure := by
        have hint : Integrable (fun x => Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) Ft.measure :=
          Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 2
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs]; calc _ ≤ |Real.cos (2 * Real.pi * x)| + |Real.cos (4 * Real.pi * x)| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                _ = 2 := by norm_num)
        have hμ_eq : Ft.measure.restrict (Set.Icc (-a) a) = Ft.measure :=
          Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hFt_comp)
        calc _ = ∫ _x in Set.Ioc (1 / 4 : ℝ) a, (2 * Real.sin (3 * Real.pi * a) * Real.sin (Real.pi / 4)) ∂Ft.measure := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Set.Ioc (1 / 4 : ℝ) a, (Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) ∂Ft.measure := by
              refine setIntegral_mono_on (integrable_const _).integrableOn
                hint.integrableOn measurableSet_Ioc fun x hx => ?_
              rw [hident]
              have hs1 : Real.sin (3 * Real.pi * a) ≤ Real.sin (3 * Real.pi * x) := by
                rw [← Real.sin_pi_sub (3 * Real.pi * a), ← Real.sin_pi_sub (3 * Real.pi * x)]
                exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
                  (by nlinarith [hx.1, Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos])
              have hs2 : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * x) :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
                  (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
              have hpos1 : 0 ≤ Real.sin (3 * Real.pi * a) :=
                le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
              have hpos2 : 0 ≤ Real.sin (Real.pi / 4) :=
                le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
              nlinarith
          _ ≤ ∫ x in Set.Icc (-a) a, (Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) ∂Ft.measure := by
              refine setIntegral_mono_set hint.integrableOn ?_ (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩)
              filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hnn x hx
          _ = ∫ x, (Real.cos (2 * Real.pi * x) - Real.cos (4 * Real.pi * x)) ∂Ft.measure := by rw [hμ_eq]
      linarith [mul_pos hc_pos htail_pos]
    let μ₁ : Measure ℝ := Ft.measure.restrict (Set.Icc (-b) a)
    let μ₂ : Measure ℝ := Ft.measure.restrict (Set.Ico (-a) (-b))
    have hμ_sum : μ₁ + μ₂ = Ft.measure := by
      have hpart : Set.Icc (-a) a = Set.Icc (-b) a ∪ Set.Ico (-a) (-b) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨h1', h2'⟩; rcases lt_or_ge x (-b) with h | h
          · exact Or.inr ⟨h1', h⟩
          · exact Or.inl ⟨h, h2'⟩
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> constructor <;> linarith
      have hdisj : Disjoint (Set.Icc (-b) a) (Set.Ico (-a) (-b)) := by
        rw [Set.disjoint_left]; intro x h1' h2'; linarith [h1'.1, h2'.2]
      have hμ_eq : Ft.measure.restrict (Set.Icc (-a) a) = Ft.measure :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hFt_comp)
      rw [← hμ_eq, hpart, Measure.restrict_union hdisj measurableSet_Ico]
    let lam1 : Measure ℝ := convM μ₁ Gt.measure
    let lam2 : Measure ℝ := convM μ₂ Gt.measure
    have : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
    have : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
    have : IsFiniteMeasure lam1 := by dsimp [lam1, convM]; infer_instance
    have : IsFiniteMeasure lam2 := by dsimp [lam2, convM]; infer_instance
    have hlam_sum : lam1 + lam2 = volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      dsimp [lam1, lam2]; rw [← convM_add_left, hμ_sum, hconv_eq_vol]
    have hlam1_supp : lam1 (Set.Icc (-2 * b) (1 / 2))ᶜ = 0 := by
      dsimp [lam1, convM]
      rw [Measure.map_apply measurable_add_prod measurableSet_Icc.compl]
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' (Set.Icc (-2 * b) (1 / 2))ᶜ ⊆
          (Set.Icc (-b) a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union,
          Set.mem_prod, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; exact hp ⟨by linarith [hnot.1.1, hnot.2.1], by linarith [hnot.1.2, hnot.2.2]⟩
      refine measure_mono_null hpre (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod]; simp [μ₁, Measure.restrict_apply measurableSet_Icc.compl]
      · rw [Measure.prod_prod, hGt_comp, mul_zero]
    have hlam2_supp : lam2 (Set.Icc (-1 / 2) 0)ᶜ = 0 := by
      dsimp [lam2, convM]
      rw [Measure.map_apply measurable_add_prod measurableSet_Icc.compl]
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' (Set.Icc (-1 / 2) 0)ᶜ ⊆
          (Set.Ico (-a) (-b))ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ico,
          Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; exact hp ⟨by linarith [hnot.1.1, hnot.2.1], by linarith [hnot.1.2, hnot.2.2]⟩
      refine measure_mono_null hpre (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod]; simp [μ₂, Measure.restrict_apply measurableSet_Ico.compl]
      · rw [Measure.prod_prod, hGt_comp, mul_zero]
    have hlam1_le : lam1 ≤ volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      rw [← hlam_sum]; exact Measure.le_add_right le_rfl
    have hlam2_le : lam2 ≤ volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
      rw [← hlam_sum]; exact Measure.le_add_left le_rfl
    have hlam1_pos : lam1.restrict (Set.Ioc (0 : ℝ) (1 / 2)) = volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)) := by
      have h2_0 : lam2.restrict (Set.Ioc (0 : ℝ) (1 / 2)) = 0 := by
        rw [Measure.restrict_eq_zero]
        exact measure_mono_null (show Set.Ioc (0 : ℝ) (1 / 2) ⊆ (Set.Icc (-1 / 2) 0)ᶜ from fun x hx hmem => by linarith [hx.1, hmem.2]) hlam2_supp
      have hsum_r := congrArg (fun m : Measure ℝ => m.restrict (Set.Ioc (0 : ℝ) (1 / 2))) hlam_sum
      rw [Measure.restrict_add, h2_0, add_zero, Measure.restrict_restrict measurableSet_Ioc] at hsum_r
      have hinter : Set.Ioc (0 : ℝ) (1 / 2) ∩ Set.Icc (-1 / 2 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) (1 / 2) :=
        Set.inter_eq_left.mpr fun x hx => ⟨by linarith [hx.1], hx.2⟩
      rwa [hinter] at hsum_r
    have hIm3 : ∫ x, (-Real.sin (6 * Real.pi * x)) ∂lam1 = 0 := by
      have hf3 : fourierM lam1 3 = 0 := by
        dsimp [lam1]; rw [fourierM_convM, h3, mul_zero]
      have h := congrArg Complex.im hf3
      unfold fourierM at h
      rw [complex_im_integral (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        have hrew : -(2 * Real.pi * Complex.I * ((3 : ℝ) : ℂ) * (x : ℂ)) =
            ((-(6 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]))] at h
      have heq : ∀ x : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * ((3 : ℝ) : ℂ) * (x : ℂ)))).im =
          -Real.sin (6 * Real.pi * x) := fun x => by
        have hrew : -(2 * Real.pi * Complex.I * ((3 : ℝ) : ℂ) * (x : ℂ)) =
            ((-(6 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp_rw [heq, Complex.zero_im] at h; exact h
    have hsin_int_half : ∫ x in Set.Ioc (0 : ℝ) (1 / 2), (-Real.sin (6 * Real.pi * x)) = -(1 / (3 * Real.pi)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => Real.cos (6 * Real.pi * t) / (6 * Real.pi)) (-Real.sin (6 * Real.pi * x)) x := by
        intro x _
        have h1 := ((hasDerivAt_id x).const_mul (6 * Real.pi)).cos
        have hpi_ne : (6 * Real.pi : ℝ) ≠ 0 := by positivity
        exact (h1.div_const (6 * Real.pi)).congr_deriv (by simp only [id_eq]; field_simp [hpi_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hcos3 : Real.cos (6 * Real.pi * (1 / 2)) = -1 := by
        have : 6 * Real.pi * (1 / 2) = Real.pi + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_pi]
      rw [hcos3]; simp; field_simp; ring
    have hsin_int_sixth : ∫ x in Set.Icc (-1 / 6 : ℝ) 0, (-Real.sin (6 * Real.pi * x)) = 1 / (3 * Real.pi) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 6 : ℝ) ≤ 0)]
      have hderiv : ∀ x ∈ Set.uIcc (-1 / 6 : ℝ) 0,
          HasDerivAt (fun t : ℝ => Real.cos (6 * Real.pi * t) / (6 * Real.pi)) (-Real.sin (6 * Real.pi * x)) x := by
        intro x _
        have h1 := ((hasDerivAt_id x).const_mul (6 * Real.pi)).cos
        have hpi_ne : (6 * Real.pi : ℝ) ≠ 0 := by positivity
        exact (h1.div_const (6 * Real.pi)).congr_deriv (by simp only [id_eq]; field_simp [hpi_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hcos1 : Real.cos (6 * Real.pi * (-1 / 6)) = -1 := by
        have : 6 * Real.pi * (-1 / 6) = -Real.pi := by ring
        rw [this, Real.cos_neg, Real.cos_pi]
      rw [hcos1]; simp; field_simp; ring
    have hsin_integrable : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
        Integrable (fun x => -Real.sin (6 * Real.pi * x)) m := fun m _ =>
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one _)
    have hsplit_lam1 : ∫ x, (-Real.sin (6 * Real.pi * x)) ∂lam1 =
        (∫ x in Set.Ico (-2 * b) (-1 / 6), (-Real.sin (6 * Real.pi * x)) ∂lam1) +
        (∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam1) +
        (∫ x in Set.Ioc 0 (1 / 2), (-Real.sin (6 * Real.pi * x)) ∂lam1) := by
      have hμ_eq : lam1.restrict (Set.Icc (-2 * b) (1 / 2)) = lam1 :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hlam1_supp)
      have hpart : Set.Icc (-2 * b) (1 / 2) = (Set.Ico (-2 * b) (-1 / 6) ∪ Set.Icc (-1 / 6) 0) ∪ Set.Ioc 0 (1 / 2) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
        constructor
        · rintro ⟨h1', h2'⟩
          rcases lt_or_ge x (-1 / 6) with h | h
          · exact Or.inl (Or.inl ⟨h1', h⟩)
          · rcases le_or_gt x 0 with h' | h'
            · exact Or.inl (Or.inr ⟨h, h'⟩)
            · exact Or.inr ⟨h', h2'⟩
        · rintro ((⟨h1', h2'⟩ | ⟨h1', h2'⟩) | ⟨h1', h2'⟩) <;> constructor <;> linarith
      have hd1 : Disjoint (Set.Ico (-2 * b) (-1 / 6)) (Set.Icc (-1 / 6) 0) := by
        rw [Set.disjoint_left]; intro x h1' h2'; linarith [h1'.2, h2'.1]
      have hd2 : Disjoint (Set.Ico (-2 * b) (-1 / 6) ∪ Set.Icc (-1 / 6) 0) (Set.Ioc 0 (1 / 2)) := by
        rw [Set.disjoint_left]; intro x h1' h2'
        rcases h1' with h | h <;> linarith [h.2, h2'.1]
      calc ∫ x, (-Real.sin (6 * Real.pi * x)) ∂lam1
          = ∫ x in Set.Icc (-2 * b) (1 / 2), (-Real.sin (6 * Real.pi * x)) ∂lam1 := by rw [hμ_eq]
        _ = ∫ x in (Set.Ico (-2 * b) (-1 / 6) ∪ Set.Icc (-1 / 6) 0) ∪ Set.Ioc 0 (1 / 2), (-Real.sin (6 * Real.pi * x)) ∂lam1 := by rw [hpart]
        _ = _ := by
          rw [setIntegral_union hd2 measurableSet_Ioc (hsin_integrable lam1).integrableOn (hsin_integrable lam1).integrableOn,
              setIntegral_union hd1 measurableSet_Icc (hsin_integrable lam1).integrableOn (hsin_integrable lam1).integrableOn]
    have hsum_sixth : (∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam1) +
        (∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam2) = 1 / (3 * Real.pi) := by
      rw [← integral_add_measure (hsin_integrable _).integrableOn (hsin_integrable _).integrableOn,
          ← Measure.restrict_add, hlam_sum, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr (show Set.Icc (-1 / 6 : ℝ) 0 ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩), hsin_int_sixth]
    have hsum_zero : (∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam2) +
        (∫ x in Set.Ico (-2 * b) (-1 / 6), (Real.sin (6 * Real.pi * x)) ∂lam1) = 0 := by
      have hpos_val : ∫ x in Set.Ioc 0 (1 / 2), (-Real.sin (6 * Real.pi * x)) ∂lam1 = -(1 / (3 * Real.pi)) := by
        rw [hlam1_pos, hsin_int_half]
      rw [hpos_val] at hsplit_lam1
      have hneg : ∫ x in Set.Ico (-2 * b) (-1 / 6), (-Real.sin (6 * Real.pi * x)) ∂lam1 =
          -(∫ x in Set.Ico (-2 * b) (-1 / 6), Real.sin (6 * Real.pi * x) ∂lam1) := integral_neg _
      linarith
    have ht1_nn : 0 ≤ ∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam2 := by
      refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 6 * Real.pi * (-x)) (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
      have h1 : Real.sin (6 * Real.pi * x) = -Real.sin (6 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
      linarith
    have ht2_nn : 0 ≤ ∫ x in Set.Ico (-2 * b) (-1 / 6), Real.sin (6 * Real.pi * x) ∂lam1 := by
      refine setIntegral_nonneg measurableSet_Ico fun x hx => ?_
      have h1 : Real.sin (6 * Real.pi * x) = Real.sin (6 * Real.pi * x + 2 * Real.pi) := (Real.sin_add_two_pi _).symm
      rw [h1]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.1, hb_le_sixth, Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos])
    have ht1_0 : ∫ x in Set.Icc (-1 / 6) 0, (-Real.sin (6 * Real.pi * x)) ∂lam2 = 0 := by linarith
    have ht2_0 : ∫ x in Set.Ico (-2 * b) (-1 / 6), Real.sin (6 * Real.pi * x) ∂lam1 = 0 := by linarith
    have hlam2_zero : lam2 (Set.Icc (-1 / 6 : ℝ) 0) = 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
        show (0 : ℝ) ≤ -Real.sin (6 * Real.pi * x)
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 6 * Real.pi * (-x)) (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
        have h1 : Real.sin (6 * Real.pi * x) = -Real.sin (6 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
        linarith) (hsin_integrable lam2).integrableOn).mp ht1_0
      have hopen : lam2 (Set.Ioo (-1 / 6 : ℝ) 0) = 0 := by
        have hae' : ∀ᵐ x ∂lam2.restrict (Set.Icc (-1 / 6 : ℝ) 0), -Real.sin (6 * Real.pi * x) = 0 :=
          hae.mono fun x hx => by simpa using hx
        rw [ae_iff] at hae'
        have hsub : Set.Ioo (-1 / 6 : ℝ) 0 ⊆ {x | ¬ (-Real.sin (6 * Real.pi * x) = 0)} := by
          intro x hx h0
          have hs : Real.sin (6 * Real.pi * (-x)) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, Real.pi_pos])
          have h1 : Real.sin (6 * Real.pi * x) = -Real.sin (6 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
          linarith
        have hsub2 : Set.Ioo (-1 / 6 : ℝ) 0 ⊆ Set.Icc (-1 / 6 : ℝ) 0 := Set.Ioo_subset_Icc_self
        have := measure_mono_null hsub hae'
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub2] at this
        exact this
      have hpts : lam2 ({(-1 / 6 : ℝ), 0} : Set ℝ) = 0 := by
        refine le_antisymm ?_ zero_le
        calc lam2 {(-1 / 6 : ℝ), 0} ≤ volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)) {(-1 / 6 : ℝ), 0} := hlam2_le _
          _ ≤ volume {(-1 / 6 : ℝ), 0} := Measure.restrict_le_self _
          _ = 0 := (Set.toFinite ({(-1 / 6 : ℝ), 0} : Set ℝ)).measure_zero volume
      have hunion : Set.Icc (-1 / 6 : ℝ) 0 ⊆ Set.Ioo (-1 / 6 : ℝ) 0 ∪ {(-1 / 6 : ℝ), 0} := by
        intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hx.2 with rfl | h2
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨h1, h2⟩
      exact measure_mono_null hunion (measure_union_null hopen hpts)
    have hlam1_zero : lam1 (Set.Ico (-2 * b) (-1 / 6 : ℝ)) = 0 := by
      have hsin_pos_int : Integrable (fun x => Real.sin (6 * Real.pi * x)) lam1 :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => by
        show (0 : ℝ) ≤ Real.sin (6 * Real.pi * x)
        rw [← Real.sin_add_two_pi (6 * Real.pi * x)]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.1, hb_le_sixth, Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos]))
        hsin_pos_int.integrableOn).mp ht2_0
      have hopen : lam1 (Set.Ioo (-2 * b) (-1 / 6 : ℝ)) = 0 := by
        have hae' : ∀ᵐ x ∂lam1.restrict (Set.Ico (-2 * b) (-1 / 6 : ℝ)), Real.sin (6 * Real.pi * x) = 0 :=
          hae.mono fun x hx => by simpa using hx
        rw [ae_iff] at hae'
        have hsub : Set.Ioo (-2 * b) (-1 / 6 : ℝ) ⊆ {x | ¬ (Real.sin (6 * Real.pi * x) = 0)} := by
          intro x hx h0
          rw [← Real.sin_add_two_pi (6 * Real.pi * x)] at h0
          have hs : Real.sin (6 * Real.pi * x + 2 * Real.pi) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, hb_le_sixth, Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos])
          linarith
        have := measure_mono_null hsub hae'
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ico_self] at this
        exact this
      have hpt : lam1 {(-2 * b : ℝ)} = 0 :=
        le_antisymm (le_trans (hlam1_le _) (le_trans (Measure.restrict_le_self _) (by simp))) zero_le
      have hunion : Set.Ico (-2 * b) (-1 / 6 : ℝ) ⊆ Set.Ioo (-2 * b) (-1 / 6 : ℝ) ∪ {(-2 * b : ℝ)} := by
        intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | h1
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, hx.2⟩
      exact measure_mono_null hunion (measure_union_null hopen hpt)
    have hlam1_eq_vol : lam1 = volume.restrict (Set.Icc (-1 / 6 : ℝ) (1 / 2)) := by
      have h1_supp : lam1 (Set.Icc (-1 / 6 : ℝ) (1 / 2))ᶜ = 0 := by
        have hsub : (Set.Icc (-1 / 6 : ℝ) (1 / 2))ᶜ ⊆ (Set.Icc (-2 * b) (1 / 2))ᶜ ∪ Set.Ico (-2 * b) (-1 / 6) := by
          intro x hx; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ico] at hx ⊢
          by_cases h1 : -2 * b ≤ x ∧ x ≤ 1 / 2
          · right; exact ⟨h1.1, by by_contra hge; push Not at hge; exact hx ⟨hge, h1.2⟩⟩
          · left; exact h1
        exact measure_mono_null hsub (measure_union_null hlam1_supp hlam1_zero)
      have h2_0 : lam2.restrict (Set.Icc (-1 / 6 : ℝ) (1 / 2)) = 0 := by
        rw [Measure.restrict_eq_zero]
        have hsub : Set.Icc (-1 / 6 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 6 : ℝ) 0 ∪ (Set.Icc (-1 / 2 : ℝ) 0)ᶜ := by
          intro x hx; rcases le_or_gt x 0 with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr (fun hmem => by linarith [h, hmem.2])
        exact measure_mono_null hsub (measure_union_null hlam2_zero hlam2_supp)
      have h1_r : lam1.restrict (Set.Icc (-1 / 6 : ℝ) (1 / 2)) = lam1 :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h1_supp)
      have hsum_r := congrArg (fun m : Measure ℝ => m.restrict (Set.Icc (-1 / 6 : ℝ) (1 / 2))) hlam_sum
      rw [Measure.restrict_add, h1_r, h2_0, add_zero, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr (show Set.Icc (-1 / 6 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) from fun x hx => ⟨by linarith [hx.1], hx.2⟩)] at hsum_r
      exact hsum_r
    have h3_dvd : ∀ k : ℤ, fourierM Gt.measure k = 0 → (3 : ℤ) ∣ k := by
      intro k hGk
      have hf0 : fourierM lam1 (k : ℝ) = 0 := by dsimp [lam1]; rw [fourierM_convM, hGk, mul_zero]
      rw [hlam1_eq_vol] at hf0
      have hre0 : ∫ x in (-1 / 6 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
        have h := congrArg Complex.re hf0
        unfold fourierM at h
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 6 : ℝ) ≤ 1 / 2)] at h
        have hre_eq : (∫ x in (-1 / 6 : ℝ)..(1 / 2),
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))).re =
            ∫ x in (-1 / 6 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 6 : ℝ) ≤ 1 / 2),
              intervalIntegral.integral_of_le (by norm_num : (-1 / 6 : ℝ) ≤ 1 / 2),
              complex_re_integral (by fun_prop : Continuous _).integrableOn_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
          have hrew : -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        simp only [Complex.ofReal_intCast, Complex.zero_re] at h
        rw [hre_eq] at h; exact h
      rcases eq_or_ne k 0 with rfl | hk0
      · exact dvd_zero 3
      · have hderiv : ∀ x ∈ Set.uIcc (-1 / 6 : ℝ) (1 / 2),
            HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
              (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := by
          intro x _
          have h1 := ((hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))).sin
          have hne : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
            mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk0)
          exact (h1.div_const (2 * Real.pi * (k : ℝ))).congr_deriv (by simp only [id_eq]; field_simp [hne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hre0
        have hsin_pi : Real.sin (2 * Real.pi * (k : ℝ) * (1 / 2)) = 0 := by
          have : 2 * Real.pi * (k : ℝ) * (1 / 2) = (k : ℝ) * Real.pi := by ring
          rw [this]; exact Real.sin_int_mul_pi k
        have hsin_neg : Real.sin (2 * Real.pi * (k : ℝ) * (-1 / 6)) = -Real.sin ((k : ℝ) * (Real.pi / 3)) := by
          have : 2 * Real.pi * (k : ℝ) * (-1 / 6) = -((k : ℝ) * (Real.pi / 3)) := by ring
          rw [this, Real.sin_neg]
        rw [hsin_pi, hsin_neg] at hre0
        have hne : (2 * Real.pi * (k : ℝ)) ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk0)
        have hsin0 : Real.sin ((k : ℝ) * (Real.pi / 3)) = 0 := by
          rw [zero_div, zero_sub, neg_div, neg_neg] at hre0
          exact (div_eq_zero_iff.mp hre0).resolve_right hne
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hm_eq : (k : ℝ) = 3 * (m : ℝ) := by nlinarith [Real.pi_pos, hm]
        have hk_eq : k = 3 * m := by exact_mod_cast hm_eq
        exact ⟨m, hk_eq⟩
    have hF_per3 : ∀ x ∈ Set.Ico (0 : ℝ) (1 - 1 / (3 : ℕ)), F (x + 1 / (3 : ℕ)) = F x + 1 / (3 : ℕ) := by
      refine stieltjes_periodic_of_fourier_dvd (d := 3) (by omega) hF0 hF1' fun k hnd => ?_
      have hk0 : k ≠ 0 := fun h => hnd (h ▸ dvd_zero 3)
      have hG_ne : fourierM Gt.measure k ≠ 0 := fun hG0 => hnd (h3_dvd k hG0)
      have hFt_0 : fourierM Ft.measure k = 0 := (mul_eq_zero.mp (hzero_int k hk0)).resolve_right hG_ne
      have hsh := fourierM_shiftStieltjes (by norm_num : (0 : ℝ) < 1) (by norm_num) hF0 hF1' a (k : ℝ)
      rw [hFt_0] at hsh
      exact (mul_eq_zero.mp hsh.symm).resolve_left (Complex.exp_ne_zero _)
    let t₁ : ℝ := 2 / 3 - r_ν
    have ht₁_mem : t₁ ∈ Set.Ico (0 : ℝ) (1 - 1 / (3 : ℕ)) := by
      dsimp [t₁]; push_cast; constructor <;> linarith
    have hFt₁ : F t₁ = 2 / 3 := by
      have h := hF_per3 t₁ ht₁_mem
      have hadd : t₁ + 1 / ((3 : ℕ) : ℝ) = 1 - r_ν := by dsimp [t₁]; push_cast; ring
      rw [hadd, hF1 (1 - r_ν) (le_refl _)] at h
      push_cast at h; linarith
    have hGt₁ : G t₁ = 1 := hG1 t₁ (by dsimp [t₁, b] at *; linarith)
    have hbd := hbound t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    rw [hFt₁, hGt₁, mul_one] at hbd
    dsimp [t₁] at hbd
    have hpos_t₁ : 0 < 2 / 3 - r_ν := by linarith
    nlinarith only [hbd, hκ, hr_lo, hpos_t₁]

set_option maxHeartbeats 800000 in
/-- **Core 1-Step Binary Splitting Lemma (Pure Measure-Sum Proof, ZERO `rnDeriv`!):**
Let `F, G : StieltjesFunction ℝ` be probability CDFs supported on `[0, 1]` with:
* `fourierM F.measure ξ * fourierM G.measure ξ = ∫ t in 0..1, exp(-2π i ξ t)` for all `ξ : ℝ`,
* `F t * G t ≤ κ * t` for all `t ∈ (0, 1)` where `κ < 8 / 5`,
* `r_ν ∈ (1 / 4, 3 / 8)` and `r_μ = 1 - r_ν` are the exact right support endpoints
  (`G(r_ν) = 1`, `∀ x < r_ν, G x < 1`, `F(r_μ) = 1`, `∀ x < r_μ, F x < 1`).
Then `F(x + 1/2) = F(x) + 1/2` for all `x ∈ [0, 1/2)`! -/
theorem binary_splitting_step {F G : StieltjesFunction ℝ} {r_ν κ : ℝ}
    (hκ : κ < 8 / 5)
    (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1)
    (hF_lt : ∀ x < 1 - r_ν, F x < 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1)
    (_hG_lt : ∀ x < r_ν, G x < 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))))
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t * G t ≤ κ * t) :
    ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2 : ℝ), F (x + 1 / 2) = F x + 1 / 2 := by
  let a : ℝ := (1 - r_ν) / 2
  let b : ℝ := r_ν / 2
  let Ft := shiftStieltjes F a
  let Gt := shiftStieltjes G b
  have ha_lo : 5 / 16 < a := by dsimp [a]; linarith
  have ha_hi : a < 3 / 8 := by dsimp [a]; linarith
  have hb_lo : 1 / 8 < b := by dsimp [b]; linarith
  have hb_hi : b < 3 / 16 := by dsimp [b]; linarith
  have hab : a + b = 1 / 2 := by dsimp [a, b]; ring
  have hF1' : ∀ x ≥ 1, F x = 1 := fun x hx => hF1 x (by linarith)
  have hFt0 : ∀ x < -a, Ft x = 0 := fun x hx => hF0 (x + a) (by linarith)
  have hFt1 : ∀ x ≥ a, Ft x = 1 := fun x hx => hF1 (x + a) (by dsimp [a] at *; linarith)
  have hGt0 : ∀ x < -b, Gt x = 0 := fun x hx => hG0 (x + b) (by linarith)
  have hGt1 : ∀ x ≥ b, Gt x = 1 := fun x hx => hG1 (x + b) (by dsimp [b] at *; linarith)
  obtain ⟨hFt_Iio, hFt_Ioi, hFt_univ, _⟩ := stieltjes_measure_support (by linarith : -a < a) (by norm_num) hFt0 hFt1
  obtain ⟨hGt_Iio, hGt_Ioi, hGt_univ, _⟩ := stieltjes_measure_support (by linarith : -b < b) (by norm_num) hGt0 hGt1
  have : IsFiniteMeasure Ft.measure := ⟨by rw [hFt_univ]; simp⟩
  have : IsFiniteMeasure Gt.measure := ⟨by rw [hGt_univ]; simp⟩
  have hFt_comp : Ft.measure (Set.Icc (-a) a)ᶜ = 0 := by
    have : (Set.Icc (-a) a)ᶜ = Set.Iio (-a) ∪ Set.Ioi a := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hFt_Iio hFt_Ioi
  have hGt_comp : Gt.measure (Set.Icc (-b) b)ᶜ = 0 := by
    have : (Set.Icc (-b) b)ᶜ = Set.Iio (-b) ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
    rw [this]; exact measure_union_null hGt_Iio hGt_Ioi
  obtain ⟨_, hzero_int, _, hconv_eq_vol⟩ := binary_centered_props hr_lo hr_hi hF0 hF1 hG0 hG1 hconv
  obtain ⟨hsym_Ft, _, hsym_Gt, _⟩ := binary_centered_symm hr_lo hr_hi hF0 hF1 hG0 hG1 hconv
  have hGt2_zero : fourierM Gt.measure 2 = 0 :=
    binary_Gt_two_zero hκ hr_lo hr_hi hF0 hF1 hF_lt hG0 hG1 hconv hbound
  -- Pure measure-sum `ρ + revM ρ = 2 * Ft.measure` forces `2 ∣ k` whenever `Gt̂(k) = 0`!
  let ρ : Measure ℝ := Ft.measure {0} • Measure.dirac 0 + (2 : ENNReal) • Ft.measure.restrict (Set.Ioc 0 a)
  have : IsFiniteMeasure ρ := by
    dsimp [ρ]
    have : IsFiniteMeasure (Ft.measure {0} • Measure.dirac (0 : ℝ)) := ⟨by simp [measure_lt_top]⟩
    have : IsFiniteMeasure ((2 : ENNReal) • Ft.measure.restrict (Set.Ioc 0 a)) :=
      ⟨by simp [ENNReal.mul_lt_top, measure_lt_top]⟩
    infer_instance
  have : IsFiniteMeasure (revM ρ) := by unfold revM; infer_instance
  have hρ_sum : ρ + revM ρ = (2 : ENNReal) • Ft.measure := by
    ext E hE
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ρ, revM,
      Measure.map_apply measurable_neg hE, Measure.restrict_apply hE,
      Measure.restrict_apply (measurable_neg hE), Measure.dirac_apply' _ hE,
      Measure.dirac_apply' _ (measurable_neg hE)]
    have hpre_neg : Neg.neg ⁻¹' E ∩ Set.Ioc 0 a = Neg.neg ⁻¹' (E ∩ Set.Ico (-a) 0) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
    have hrev_Ico : Ft.measure (Neg.neg ⁻¹' E ∩ Set.Ioc 0 a) = Ft.measure (E ∩ Set.Ico (-a) 0) := by
      rw [hpre_neg, ← Measure.map_apply measurable_neg (hE.inter measurableSet_Ico)]
      change (revM Ft.measure) (E ∩ Set.Ico (-a) 0) = _
      rw [hsym_Ft]
    rw [hrev_Ico]
    have hdir_neg : Set.indicator (Neg.neg ⁻¹' E) (1 : ℝ → ENNReal) 0 = Set.indicator E (1 : ℝ → ENNReal) 0 := by
      by_cases h0E : (0 : ℝ) ∈ E <;> simp [h0E]
    rw [hdir_neg]
    have hzero_term : Ft.measure {0} * Set.indicator E (1 : ℝ → ENNReal) 0 = Ft.measure (E ∩ {0}) := by
      by_cases h0E : (0 : ℝ) ∈ E
      · have : E ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0E)
        simp [h0E, this]
      · have : E ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0E
        simp [h0E, this]
    rw [hzero_term]
    have hFt_E : Ft.measure E = Ft.measure (E ∩ Set.Ico (-a) 0) + Ft.measure (E ∩ {0}) + Ft.measure (E ∩ Set.Ioc 0 a) := by
      have hμ_eq : Ft.measure.restrict (Set.Icc (-a) a) = Ft.measure :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hFt_comp)
      have h1 : Ft.measure E = Ft.measure (E ∩ Set.Icc (-a) a) := by
        rw [← Measure.restrict_apply hE, hμ_eq]
      have hpart : E ∩ Set.Icc (-a) a = (E ∩ Set.Ico (-a) 0 ∪ E ∩ {0}) ∪ E ∩ Set.Ioc 0 a := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ico,
          Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨hxE, h1', h2'⟩
          rcases lt_trichotomy x 0 with h | rfl | h
          · exact Or.inl (Or.inl ⟨hxE, h1', h⟩)
          · exact Or.inl (Or.inr ⟨hxE, rfl⟩)
          · exact Or.inr ⟨hxE, h, h2'⟩
        · rintro ((⟨hxE, h1', h2'⟩ | ⟨hxE, rfl⟩) | ⟨hxE, h1', h2'⟩)
          · exact ⟨hxE, h1', by linarith⟩
          · exact ⟨hxE, by linarith, by linarith⟩
          · exact ⟨hxE, by linarith, h2'⟩
      have hd1 : Disjoint (E ∩ Set.Ico (-a) 0) (E ∩ {0}) := by
        rw [Set.disjoint_left]; intro x h1' h2'; rw [Set.mem_singleton_iff.mp h2'.2] at h1'; linarith [h1'.2.2]
      have hd2 : Disjoint (E ∩ Set.Ico (-a) 0 ∪ E ∩ {0}) (E ∩ Set.Ioc 0 a) := by
        rw [Set.disjoint_left]; intro x h1' h2'
        rcases h1' with h | h
        · linarith [h.2.2, h2'.2.1]
        · rw [Set.mem_singleton_iff.mp h.2] at h2'; linarith [h2'.2.1]
      rw [h1, hpart, measure_union hd2 (hE.inter measurableSet_Ioc),
          measure_union hd1 (hE.inter (measurableSet_singleton 0))]
    rw [hFt_E]; ring
  let lam : Measure ℝ := convM ρ Gt.measure
  have : IsFiniteMeasure lam := by dsimp [lam, convM]; infer_instance
  have hlam_rev : revM lam = convM (revM ρ) Gt.measure := by
    dsimp [lam]; rw [revM_convM, hsym_Gt]
  have hlam_sum : lam + revM lam = (2 : ENNReal) • volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [hlam_rev]; dsimp [lam]
    rw [← convM_add_left, hρ_sum, convM_smul_left (2 : ENNReal) _ _ (by norm_num), hconv_eq_vol]
  have hρ_supp : ρ (Set.Icc 0 a)ᶜ = 0 := by
    dsimp [ρ]; simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc.compl, Measure.dirac_apply' _ measurableSet_Icc.compl]
    have h0_not : (0 : ℝ) ∉ (Set.Icc 0 a)ᶜ := by simp; linarith
    have hinter : (Set.Icc 0 a)ᶜ ∩ Set.Ioc 0 a = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩; exact h1 ⟨le_of_lt h2, h3⟩
    simp [h0_not, hinter]
  have hlam_supp : lam (Set.Icc (-b) (1 / 2))ᶜ = 0 := by
    dsimp [lam, convM]
    rw [Measure.map_apply measurable_add_prod measurableSet_Icc.compl]
    have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' (Set.Icc (-b) (1 / 2))ᶜ ⊆
        (Set.Icc 0 a)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc (-b) b)ᶜ := by
      intro p hp; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union,
        Set.mem_prod, Set.mem_univ, and_true, true_and] at hp ⊢
      by_contra hnot; push Not at hnot; exact hp ⟨by linarith [hnot.1.1, hnot.2.1], by linarith [hnot.1.2, hnot.2.2]⟩
    refine measure_mono_null hpre (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hρ_supp, zero_mul]
    · rw [Measure.prod_prod, hGt_comp, mul_zero]
  have hlam_le : lam ≤ (2 : ENNReal) • volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [← hlam_sum]; exact Measure.le_add_right le_rfl
  have hlam_pt0 : lam ({0} : Set ℝ) = 0 := by
    refine le_antisymm ?_ zero_le
    calc lam ({0} : Set ℝ) ≤ ((2 : ENNReal) • volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) {0} := hlam_le _
      _ = 2 * (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) {0} := by simp [Measure.smul_apply, smul_eq_mul]
      _ ≤ 2 * volume ({0} : Set ℝ) := mul_le_mul' le_rfl (Measure.restrict_le_self _)
      _ = 0 := by simp
  have hlam_neg_zero : lam (Set.Ico (-b) 0) = 0 := by
    have hIm2 : ∫ x, (-Real.sin (4 * Real.pi * x)) ∂lam = 0 := by
      have hf2 : fourierM lam 2 = 0 := by dsimp [lam]; rw [fourierM_convM, hGt2_zero, mul_zero]
      have h := congrArg Complex.im hf2
      unfold fourierM at h
      rw [complex_im_integral (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        have hrew : -(2 * Real.pi * Complex.I * ((2 : ℝ) : ℂ) * (x : ℂ)) =
            ((-(4 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]))] at h
      have heq : ∀ x : ℝ, (Complex.exp (-(2 * Real.pi * Complex.I * ((2 : ℝ) : ℂ) * (x : ℂ)))).im =
          -Real.sin (4 * Real.pi * x) := fun x => by
        have hrew : -(2 * Real.pi * Complex.I * ((2 : ℝ) : ℂ) * (x : ℂ)) =
            ((-(4 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp_rw [heq, Complex.zero_im] at h; exact h
    have hsin4_int : ∀ (m : Measure ℝ) [IsFiniteMeasure m], Integrable (fun x => -Real.sin (4 * Real.pi * x)) m := fun m _ =>
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one _)
    have hvol0 : ∫ x in Set.Icc (0 : ℝ) (1 / 2), (-Real.sin (4 * Real.pi * x)) = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => Real.cos (4 * Real.pi * t) / (4 * Real.pi)) (-Real.sin (4 * Real.pi * x)) x := by
        intro x _
        have h1 := ((hasDerivAt_id x).const_mul (4 * Real.pi)).cos
        have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
        exact (h1.div_const (4 * Real.pi)).congr_deriv (by simp only [id_eq]; field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hcos2 : Real.cos (4 * Real.pi * (1 / 2)) = 1 := by
        have : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
        rw [this, Real.cos_two_pi]
      rw [hcos2]; simp
    have hsplit_lam : ∫ x, (-Real.sin (4 * Real.pi * x)) ∂lam =
        (∫ x in Set.Ico (-b) 0, (-Real.sin (4 * Real.pi * x)) ∂lam) +
        (∫ x in Set.Icc 0 (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂lam) := by
      have hμ_eq : lam.restrict (Set.Icc (-b) (1 / 2)) = lam :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hlam_supp)
      have hpart : Set.Icc (-b) (1 / 2) = Set.Ico (-b) 0 ∪ Set.Icc 0 (1 / 2) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_or_ge x 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      have hd : Disjoint (Set.Ico (-b) 0) (Set.Icc 0 (1 / 2)) := by
        rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
      calc ∫ x, (-Real.sin (4 * Real.pi * x)) ∂lam
          = ∫ x in Set.Icc (-b) (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂lam := by rw [hμ_eq]
        _ = ∫ x in Set.Ico (-b) 0 ∪ Set.Icc 0 (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂lam := by rw [hpart]
        _ = _ := setIntegral_union hd measurableSet_Icc (hsin4_int lam).integrableOn (hsin4_int lam).integrableOn
    have hsum_pos : (∫ x in Set.Icc 0 (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂lam) +
        (∫ x in Set.Icc 0 (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂revM lam) = 0 := by
      have : IsFiniteMeasure (revM lam) := by unfold revM; infer_instance
      rw [← integral_add_measure (hsin4_int _).integrableOn (hsin4_int _).integrableOn,
          ← Measure.restrict_add, hlam_sum, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr (show Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) from fun x hx => ⟨by linarith [hx.1], hx.2⟩),
          integral_smul_measure, hvol0, smul_zero]
    have hrev_int : ∫ x in Set.Icc 0 (1 / 2), (-Real.sin (4 * Real.pi * x)) ∂revM lam =
        -(∫ x in Set.Ico (-b) 0, (-Real.sin (4 * Real.pi * x)) ∂lam) := by
      have hrev_supp : (revM lam) (Set.Icc (-1 / 2) b)ᶜ = 0 := by
        rw [revM, Measure.map_apply measurable_neg measurableSet_Icc.compl]
        have hpre : Neg.neg ⁻¹' (Set.Icc (-1 / 2) b)ᶜ = (Set.Icc (-b) (1 / 2))ᶜ := by
          ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc]
          constructor <;> (intro h ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩)
        rw [hpre]; exact hlam_supp
      have hsub_eq : (revM lam).restrict (Set.Icc 0 (1 / 2)) = (revM lam).restrict (Set.Ioc 0 b) := by
        have hpart : Set.Icc (0 : ℝ) (1 / 2) = ({0} ∪ Set.Ioc 0 b) ∪ Set.Ioc b (1 / 2) := by
          ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | h1'
            · exact Or.inl (Or.inl rfl)
            · rcases le_or_gt x b with h3 | h3; exact Or.inl (Or.inr ⟨h1', h3⟩); exact Or.inr ⟨h3, h2⟩
          · rintro ((rfl | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith
        have h0' : (revM lam) {0} = 0 := by
          rw [revM, Measure.map_apply measurable_neg (measurableSet_singleton 0)]
          have : Neg.neg ⁻¹' ({0} : Set ℝ) = {0} := by ext x; simp
          rw [this]; exact hlam_pt0
        have hhi : (revM lam) (Set.Ioc b (1 / 2)) = 0 :=
          measure_mono_null (show Set.Ioc b (1 / 2) ⊆ (Set.Icc (-1 / 2) b)ᶜ from fun x hx hmem => by linarith [hx.1, hmem.2]) hrev_supp
        have hd_out : Disjoint (({0} : Set ℝ) ∪ Set.Ioc 0 b) (Set.Ioc b (1 / 2)) := by
          rw [Set.disjoint_left]; intro x h1 h2
          rcases h1 with h1' | h1'
          · rw [Set.mem_singleton_iff.mp h1'] at h2; linarith [h2.1]
          · linarith [h1'.2, h2.1]
        have hd_in : Disjoint ({0} : Set ℝ) (Set.Ioc 0 b) := by
          rw [Set.disjoint_left]; intro x h1 h2
          rw [Set.mem_singleton_iff.mp h1] at h2; linarith [h2.1]
        rw [hpart, Measure.restrict_union hd_out measurableSet_Ioc,
            Measure.restrict_union hd_in measurableSet_Ioc,
            Measure.restrict_eq_zero.mpr h0', Measure.restrict_eq_zero.mpr hhi, zero_add, add_zero]
      rw [hsub_eq]
      have hmap_r : (revM lam).restrict (Set.Ioc 0 b) = Measure.map (fun x : ℝ => -x) (lam.restrict (Set.Ico (-b) 0)) := by
        ext s hs
        rw [Measure.restrict_apply hs, revM, Measure.map_apply measurable_neg (hs.inter measurableSet_Ioc),
            Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs)]
        congr 1; ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
      rw [hmap_r, integral_map measurable_neg.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
      rw [mul_neg, Real.sin_neg]
    have h2int0 : ∫ x in Set.Ico (-b) 0, (-Real.sin (4 * Real.pi * x)) ∂lam = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => by
      show (0 : ℝ) ≤ -Real.sin (4 * Real.pi * x)
      have h1 : Real.sin (4 * Real.pi * x) = -Real.sin (4 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 4 * Real.pi * (-x)) (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, hb_hi, Real.pi_pos])
      linarith) (hsin4_int lam).integrableOn).mp h2int0
    have hae' : ∀ᵐ x ∂lam.restrict (Set.Ico (-b) 0), -Real.sin (4 * Real.pi * x) = 0 :=
      hae.mono fun x hx => by simpa using hx
    rw [ae_iff] at hae'
    have hsub : Set.Ico (-b) 0 ⊆ {x | ¬ (-Real.sin (4 * Real.pi * x) = 0)} := by
      intro x hx h0
      have h1 : Real.sin (4 * Real.pi * x) = -Real.sin (4 * Real.pi * (-x)) := by rw [← Real.sin_neg]; congr 1; ring
      have h2 : 0 < Real.sin (4 * Real.pi * (-x)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.2, Real.pi_pos]) (by nlinarith [hx.1, hb_hi, Real.pi_pos])
      linarith
    have := measure_mono_null hsub hae'
    rwa [Measure.restrict_apply measurableSet_Ico, Set.inter_self] at this
  have hlam_eq_vol : lam = (2 : ENNReal) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hlam_supp0 : lam (Set.Icc (0 : ℝ) (1 / 2))ᶜ = 0 := by
      have hsub : (Set.Icc (0 : ℝ) (1 / 2))ᶜ ⊆ (Set.Icc (-b) (1 / 2))ᶜ ∪ Set.Ico (-b) 0 := by
        intro x hx; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ico] at hx ⊢
        by_cases h1 : -b ≤ x ∧ x ≤ 1 / 2
        · right; exact ⟨h1.1, by by_contra hge; push Not at hge; exact hx ⟨hge, h1.2⟩⟩
        · left; exact h1
      exact measure_mono_null hsub (measure_union_null hlam_supp hlam_neg_zero)
    have hrev_0 : (revM lam).restrict (Set.Icc (0 : ℝ) (1 / 2)) = 0 := by
      rw [Measure.restrict_eq_zero]
      have hpt0 : (revM lam) {0} = 0 := by
        rw [revM, Measure.map_apply measurable_neg (measurableSet_singleton 0)]
        have : Neg.neg ⁻¹' ({0} : Set ℝ) = {0} := by ext x; simp
        rw [this]; exact hlam_pt0
      have hpos0 : (revM lam) (Set.Ioc (0 : ℝ) (1 / 2)) = 0 := by
        rw [revM, Measure.map_apply measurable_neg measurableSet_Ioc]
        have hpre : Neg.neg ⁻¹' Set.Ioc (0 : ℝ) (1 / 2) ⊆ (Set.Icc (0 : ℝ) (1 / 2))ᶜ := by
          intro x hx; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
          intro h; linarith [h.1, hx.1]
        exact measure_mono_null hpre hlam_supp0
      have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ {0} ∪ Set.Ioc (0 : ℝ) (1 / 2) := by
        intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hx.2⟩
      exact measure_mono_null hsub (measure_union_null hpt0 hpos0)
    have hlam_r : lam.restrict (Set.Icc (0 : ℝ) (1 / 2)) = lam :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hlam_supp0)
    have hsum_r := congrArg (fun m : Measure ℝ => m.restrict (Set.Icc (0 : ℝ) (1 / 2))) hlam_sum
    rw [Measure.restrict_add, hlam_r, hrev_0, add_zero, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (show Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) from fun x hx => ⟨by linarith [hx.1], hx.2⟩)] at hsum_r
    exact hsum_r
  have h2_dvd : ∀ k : ℤ, fourierM Gt.measure k = 0 → (2 : ℤ) ∣ k := by
    intro k hGk
    have hf0 : fourierM lam (k : ℝ) = 0 := by dsimp [lam]; rw [fourierM_convM, hGk, mul_zero]
    rw [hlam_eq_vol] at hf0
    unfold fourierM at hf0
    rw [integral_smul_measure, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hf0
    have hint0 : ∫ x in (0 : ℝ)..(1 / 2), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
      simp only [ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_ofNat] at hf0
      exact (mul_eq_zero.mp hf0).resolve_left (by norm_num)
    rcases eq_or_ne k 0 with rfl | hk0
    · exact dvd_zero 2
    · let c : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
      have hc_ne : c ≠ 0 := by
        dsimp [c]
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk0))
      have heval := integral_exp_mul_eq hc_ne (0 : ℝ) (1 / 2)
      have hrew : ∫ x in (0 : ℝ)..(1 / 2), Complex.exp (c * (x : ℂ)) = 0 := by simpa [c, neg_mul] using hint0
      rw [hrew] at heval
      have hexp1 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = 1 := by
        have hnum : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - 1 = 0 := by
          have : (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - 1) / c = 0 := by
            simpa using heval.symm
          exact (div_eq_zero_iff.mp this).resolve_right hc_ne
        exact sub_eq_zero.mp hnum
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨m, hm⟩ := hexp1
      have hre : c * ((1 / 2 : ℝ) : ℂ) = ((-(Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      have hrhs : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hre, hrhs] at hm
      have hIm := congrArg Complex.im hm
      simp only [Complex.mul_I_im, Complex.ofReal_re] at hIm
      have hk_r : (k : ℝ) = -2 * (m : ℝ) := by nlinarith [Real.pi_pos]
      have hk_z : k = 2 * (-m) := by exact_mod_cast (by push_cast; linarith : (k : ℝ) = ((2 * (-m) : ℤ) : ℝ))
      exact ⟨-m, hk_z⟩
  have hF_per2 := stieltjes_periodic_of_fourier_dvd (d := 2) (le_refl 2) hF0 hF1' fun k hnd => by
    have hk0 : k ≠ 0 := fun h => hnd (h ▸ dvd_zero 2)
    have hG_ne : fourierM Gt.measure k ≠ 0 := fun hG0 => hnd (h2_dvd k hG0)
    have hFt_0 : fourierM Ft.measure k = 0 := (mul_eq_zero.mp (hzero_int k hk0)).resolve_right hG_ne
    have hsh := fourierM_shiftStieltjes (by norm_num : (0 : ℝ) < 1) (by norm_num) hF0 hF1' a (k : ℝ)
    rw [hFt_0] at hsh
    exact (mul_eq_zero.mp hsh.symm).resolve_left (Complex.exp_ne_zero _)
  intro x hx
  have hx' : x ∈ Set.Ico (0 : ℝ) (1 - 1 / ((2 : ℕ) : ℝ)) := ⟨hx.1, by push_cast; linarith [hx.2]⟩
  have h := hF_per2 x hx'
  push_cast at h; exact h

set_option maxHeartbeats 800000 in
/-- **Dynamical Fixed-Point Rigidity (`binary_endpoint_eq_one_third`):**
Iterating `binary_splitting_step` and rescaling by `2` yields `r_{k+1} = 1 - 2 r_k ∈ (1/4, 3/8)`
for all `k : ℕ`, forcing `r_ν = 1 / 3`! -/
theorem binary_endpoint_eq_one_third {F G : StieltjesFunction ℝ} {r_ν κ : ℝ}
    (hκ : κ < 8 / 5)
    (hr_lo : 1 / 4 < r_ν) (hr_hi : r_ν < 3 / 8)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1 - r_ν, F x = 1) (hF_lt : ∀ x < 1 - r_ν, F x < 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1 : ∀ x ≥ r_ν, G x = 1) (hG_lt : ∀ x < r_ν, G x < 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))))
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t * G t ≤ κ * t) :
    r_ν = 1 / 3 := by
  -- Prove by induction on k that for ALL k : ℕ, ∃ (F' G' r') satisfying the EXACT same hypotheses with r' - 1/3 = (-2)^k * (r_ν - 1/3)!
  suffices hind : ∀ k : ℕ, ∃ (F' G' : StieltjesFunction ℝ) (r' : ℝ),
      1 / 4 < r' ∧ r' < 3 / 8 ∧
      (∀ x < 0, F' x = 0) ∧ (∀ x ≥ 1 - r', F' x = 1) ∧ (∀ x < 1 - r', F' x < 1) ∧
      (∀ x < 0, G' x = 0) ∧ (∀ x ≥ r', G' x = 1) ∧ (∀ x < r', G' x < 1) ∧
      (∀ ξ : ℝ, fourierM F'.measure ξ * fourierM G'.measure ξ =
        ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, F' t * G' t ≤ κ * t) ∧
      r' - 1 / 3 = (-2 : ℝ) ^ k * (r_ν - 1 / 3) by
    by_contra hne
    have hpos : 0 < |r_ν - 1 / 3| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |r_ν - 1 / 3|)
    obtain ⟨_, _, r', hr'_lo, hr'_hi, _, _, _, _, _, _, _, _, hrec⟩ := hind k
    have habs : |r' - 1 / 3| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
    have hpow : |r' - 1 / 3| = (2 : ℝ) ^ k * |r_ν - 1 / 3| := by
      rw [hrec, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk_lt_2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by omega : 1 < 2)
    have hgt1 : 1 < (2 : ℝ) ^ k * |r_ν - 1 / 3| := by
      have h1 : 1 / |r_ν - 1 / 3| < (2 : ℝ) ^ k := lt_trans hk hk_lt_2k
      exact (div_lt_iff₀ hpos).mp h1
    linarith
  intro k
  induction k with
  | zero =>
    exact ⟨F, G, r_ν, hr_lo, hr_hi, hF0, hF1, hF_lt, hG0, hG1, hG_lt, hconv, hbound, by simp⟩
  | succ k ih =>
    obtain ⟨Fk, Gk, rk, hrk_lo, hrk_hi, hFk0, hFk1, hFk_lt, hGk0, hGk1, hGk_lt, hconvk, hboundk, hreck⟩ := ih
    have hper := binary_splitting_step hκ hrk_lo hrk_hi hFk0 hFk1 hFk_lt hGk0 hGk1 hGk_lt hconvk hboundk
    -- Rescale by 2 and swap: F_{k+1}(u) = Gk(u/2), G_{k+1}(u) = min 1 (2 * Fk(u/2)), r_{k+1} = 1 - 2 rk!
    let r1 : ℝ := 1 - 2 * rk
    let F1 : StieltjesFunction ℝ :=
      { toFun := fun u => Gk (u / 2)
        mono' := fun _ _ h => Gk.mono (by linarith)
        right_continuous' := fun x =>
          ContinuousWithinAt.comp (f := fun t : ℝ => t / 2) (g := (Gk : ℝ → ℝ))
            (Gk.right_continuous (x / 2)) (continuousWithinAt_id.div_const 2)
            (fun t ht => by change x / 2 ≤ t / 2; linarith [Set.mem_Ici.mp ht]) }
    let G1 : StieltjesFunction ℝ :=
      { toFun := fun u => min 1 (2 * Fk (u / 2))
        mono' := fun _ _ h => min_le_min_left 1 (mul_le_mul_of_nonneg_left (Fk.mono (by linarith)) (by norm_num))
        right_continuous' := fun x =>
          continuousWithinAt_const.min
            (continuousWithinAt_const.mul
              (ContinuousWithinAt.comp (f := fun t : ℝ => t / 2) (g := (Fk : ℝ → ℝ))
                (Fk.right_continuous (x / 2)) (continuousWithinAt_id.div_const 2)
                (fun t ht => by change x / 2 ≤ t / 2; linarith [Set.mem_Ici.mp ht]))) }
    have hF1_0 : ∀ u < 0, F1 u = 0 := fun u hu => hGk0 (u / 2) (by linarith)
    have hF1_1 : ∀ u ≥ 1 - r1, F1 u = 1 := fun u hu => hGk1 (u / 2) (by dsimp [r1] at hu; linarith)
    have hF1_lt : ∀ u < 1 - r1, F1 u < 1 := fun u hu => hGk_lt (u / 2) (by dsimp [r1] at hu; linarith)
    have hG1_0 : ∀ u < 0, G1 u = 0 := fun u hu => by
      dsimp [G1]; rw [hFk0 (u / 2) (by linarith)]; norm_num
    have hG1_1 : ∀ u ≥ r1, G1 u = 1 := fun u hu => by
      dsimp [G1]; rw [min_eq_left_iff]
      -- At u = r1 = 1 - 2 rk: u / 2 = 1/2 - rk ∈ [0, 1/2), and (u/2) + 1/2 = 1 - rk!
      have hhalf : Fk (r1 / 2) = 1 / 2 := by
        have h := hper (r1 / 2) ⟨by dsimp [r1]; linarith, by dsimp [r1]; linarith⟩
        have hadd : r1 / 2 + 1 / 2 = 1 - rk := by dsimp [r1]; ring
        rw [hadd, hFk1 (1 - rk) (le_refl _)] at h; linarith
      have hmono := Fk.mono (show r1 / 2 ≤ u / 2 by linarith)
      linarith
    have hG1_lt : ∀ u < r1, G1 u < 1 := fun u hu => by
      dsimp [G1]
      rcases lt_or_ge u 0 with hu0 | hu0
      · rw [hFk0 (u / 2) (by linarith)]; norm_num
      · have h := hper (u / 2) ⟨by linarith, by dsimp [r1] at hu; linarith⟩
        have hlt := hFk_lt (u / 2 + 1 / 2) (by dsimp [r1] at hu; linarith)
        rw [min_lt_iff]; right; linarith
    -- Scale-invariance of F1(t) * G1(t) ≤ κ * t on (0, 1)!
    have hbound1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F1 t * G1 t ≤ κ * t := fun t ht => by
      have hG1_le : G1 t ≤ 2 * Fk (t / 2) := min_le_right _ _
      have hF1_nn : 0 ≤ F1 t := by
        dsimp [F1]; have := Gk.mono (show -1 ≤ t / 2 by linarith [ht.1]); rw [hGk0 (-1) (by norm_num)] at this; exact this
      have hb := hboundk (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc F1 t * G1 t ≤ Gk (t / 2) * (2 * Fk (t / 2)) := mul_le_mul_of_nonneg_left hG1_le hF1_nn
        _ = 2 * (Fk (t / 2) * Gk (t / 2)) := by ring
        _ ≤ 2 * (κ * (t / 2)) := by linarith
        _ = κ * t := by ring
    -- Check r1 ∈ (1/4, 3/8) AUTOMATICALLY from hrk_hi and hbound1 at t ↓ 1 - r1 = 2 rk!
    have hr1_lo : 1 / 4 < r1 := by dsimp [r1]; linarith
    have hr1_hi : r1 < 3 / 8 := by
      -- Since 1 - r1 = 2 rk ∈ (1/2, 3/4) ⊂ (0, 1) and r1 < 1/2 < 1 - r1:
      -- At t = 1 - r1 ∈ (0, 1), F1(1 - r1) = 1 and G1(1 - r1) = 1, so 1 ≤ κ * (1 - r1) < (8/5) * (1 - r1) → 1 - r1 > 5/8 → r1 < 3/8!!
      have h1r1_mem : 1 - r1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r1]; linarith, by dsimp [r1]; linarith⟩
      have hb := hbound1 (1 - r1) h1r1_mem
      rw [hF1_1 (1 - r1) (le_refl _), hG1_1 (1 - r1) (by dsimp [r1]; linarith), mul_one] at hb
      nlinarith
    -- Check Fourier convolution identity for (F1, G1):
    -- fourierM Fk.measure ξ = ((1 + exp(-π i ξ)) / 2) * fourierM G1.measure (ξ / 2) and fourierM Gk.measure ξ = fourierM F1.measure (ξ / 2)!
    have hconv1 : ∀ η : ℝ, fourierM F1.measure η * fourierM G1.measure η =
        ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ))) := by
      have hFk1' : ∀ x ≥ 1, Fk x = 1 := fun x hx => hFk1 x (by linarith)
      have hGk1' : ∀ x ≥ 1, Gk x = 1 := fun x hx => hGk1 x (by linarith)
      have hF1_1' : ∀ x ≥ 1, F1 x = 1 := fun x hx => hF1_1 x (by linarith)
      have hG1_1' : ∀ x ≥ 1, G1 x = 1 := fun x hx => hG1_1 x (by linarith)
      have hG_scale : ∀ η : ℝ, fourierM Gk.measure (2 * η) = fourierM F1.measure η := fun η => by
        rw [fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hGk0 hGk1' (2 * η),
            fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hF1_0 hF1_1' η]
        -- Since Gk x = 1 for x ≥ 1/2 (as rk < 3/8 < 1/2!), split ∫_0^1 into ∫_0^{1/2} + ∫_{1/2}^1!
        have hGk_half : ∀ x ≥ 1 / 2, Gk x = 1 := fun x hx => hGk1 x (by linarith)
        have hsplit : ∫ y in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ) =
            (∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ)) +
            (∫ y in (1 / 2 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ)))) := by
          have hint1 : IntervalIntegrable (fun y => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ)) volume 0 (1 / 2) := by
            refine intervalIntegrable_of_bound ((by fun_prop : Continuous _).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.measurable.comp Gk.mono.measurable).aestronglyMeasurable) 1 (Eventually.of_forall fun x => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hrew : -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (x : ℂ)) =
                ((-(4 * Real.pi * η * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul]
            have h0 := Gk.mono (show min x (-1) ≤ x from min_le_left _ _)
            rw [hGk0 (min x (-1)) (by linarith [min_le_right x (-1)])] at h0
            have h1 := Gk.mono (show x ≤ max x 1 from le_max_left _ _)
            rw [hGk1' (max x 1) (by linarith [le_max_right x 1])] at h1
            rw [abs_of_nonneg h0]; exact h1
          have hint2 : IntervalIntegrable (fun y => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ)) volume (1 / 2) 1 := by
            refine ((by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))).intervalIntegrable (1 / 2) 1).congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
            rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy
            simp [hGk_half y (le_of_lt hy.1)]
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          congr 1
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy
          simp [hGk_half y hy.1]
        rw [hsplit, mul_add]
        -- Substitute y = u / 2 in the first integral and apply FTC to the second!
        have hsub1 : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
            ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ) =
            (2 * Real.pi * Complex.I * (η : ℂ)) *
            ∫ u in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) * (F1 u : ℂ) := by
          have hcomp := intervalIntegral.integral_comp_div
            (f := fun y : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Gk y : ℂ))
            (a := 0) (b := 1) (c := (2 : ℝ)) (by norm_num)
          rw [zero_div, Complex.real_smul, Complex.ofReal_ofNat] at hcomp
          have hrew_f : ∀ u : ℝ,
              Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((u / 2 : ℝ) : ℂ))) * (Gk (u / 2) : ℂ) =
              Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) * (F1 u : ℂ) := fun u => by
            dsimp [F1]; congr 2; push_cast; ring
          simp_rw [hrew_f] at hcomp
          rw [hcomp]; push_cast; ring
        have hsub2 : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
            ∫ y in (1 / 2 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (1 : ℂ))) -
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ))) := by
          rcases eq_or_ne η 0 with rfl | hη0
          · simp
          · let c : ℂ := -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ))
            have hc_ne : c ≠ 0 := by
              dsimp [c]; push_cast
              have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
              exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero)
                (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη0)))
            have hftc := integral_exp_mul_eq hc_ne (1 / 2 : ℝ) 1
            have hrew : ∫ y in (1 / 2 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) =
                (Complex.exp (c * (1 : ℂ)) - Complex.exp (c * ((1 / 2 : ℝ) : ℂ))) / c := by
              simpa [c, neg_mul] using hftc
            rw [hrew]
            have hmul_c : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
                ((Complex.exp (c * (1 : ℂ)) - Complex.exp (c * ((1 / 2 : ℝ) : ℂ))) / c) =
                -(Complex.exp (c * (1 : ℂ)) - Complex.exp (c * ((1 / 2 : ℝ) : ℂ))) := by
              have hneg_c : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) = -c := by dsimp [c]; ring
              rw [hneg_c, neg_mul, mul_div_cancel₀ _ hc_ne]
            rw [hmul_c]
            have hhalf_e : c * ((1 / 2 : ℝ) : ℂ) = -(2 * Real.pi * Complex.I * (η : ℂ) * (1 : ℂ)) := by
              dsimp [c]; push_cast; ring
            have hone_e : c * (1 : ℂ) = -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ)) := by
              dsimp [c]; ring
            rw [hhalf_e, hone_e]; ring
        rw [hsub1, hsub2]; push_cast; ring
      have hF_scale : ∀ η : ℝ, fourierM Fk.measure (2 * η) =
          ((1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2) * fourierM G1.measure η := fun η => by
        rw [fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hFk0 hFk1' (2 * η),
            fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hG1_0 hG1_1' η]
        -- Split ∫_0^1 Fk into ∫_0^{1/2} Fk(y) + ∫_0^{1/2} (Fk(y) + 1/2) * exp(-2π i η) using Fk(y + 1/2) = Fk(y) + 1/2!
        have hintFk : ∀ a' b' : ℝ, IntervalIntegrable
            (fun y => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) volume a' b' := by
          intro a' b'
          refine intervalIntegrable_of_bound ((by fun_prop : Continuous _).aestronglyMeasurable.mul
            (Complex.continuous_ofReal.measurable.comp Fk.mono.measurable).aestronglyMeasurable) 1 (Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hrew : -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (x : ℂ)) =
              ((-(4 * Real.pi * η * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul]
          have h0 := Fk.mono (show min x (-1) ≤ x from min_le_left _ _)
          rw [hFk0 (min x (-1)) (by linarith [min_le_right x (-1)])] at h0
          have h1 := Fk.mono (show x ≤ max x 1 from le_max_left _ _)
          rw [hFk1' (max x 1) (by linarith [le_max_right x 1])] at h1
          rw [abs_of_nonneg h0]; exact h1
        rw [← intervalIntegral.integral_add_adjacent_intervals (hintFk 0 (1 / 2)) (hintFk (1 / 2) 1)]
        have hsecond : ∫ y in (1 / 2 : ℝ)..(1 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ) =
            Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
              ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
               (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ)))) := by
          have hcomp := intervalIntegral.integral_comp_add_right
            (fun y : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ))
            (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
          have hb1 : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
          have hb2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
          rw [hb1, hb2] at hcomp
          rw [← hcomp]
          have hcongr_ae : ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((y + 1 / 2 : ℝ) : ℂ))) * (Fk (y + 1 / 2) : ℂ) =
              ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
              (Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                (Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
               Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) * ((1 / 2 : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne_half : ∀ᵐ y ∂volume, y ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
            filter_upwards [hne_half] with y hy hmem
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
            rw [hper y ⟨le_of_lt hmem.1, lt_of_le_of_ne hmem.2 hy⟩]
            have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((y + 1 / 2 : ℝ) : ℂ))) =
                Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp]; push_cast; ring
          rw [hcongr_ae, intervalIntegral.integral_add ((hintFk 0 (1 / 2)).const_mul _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
          ring
        rw [hsecond]
        -- On [0, 1/2), 2 * Fk(y) = G1(2y) (since Fk(y) ≤ Fk(r1/2) = 1/2 for y < 1/2? Wait: Fk(1/2^-) = 1/2, so for ALL y ∈ (0, 1/2), 2 * Fk(y) ≤ 1, hence G1(2y) = 2 * Fk(y)!)
        have hFk_half_le : ∀ y < 1 / 2, 2 * Fk y ≤ 1 := fun y hy => by
          rcases lt_or_ge y 0 with hy0 | hy0
          · rw [hFk0 y hy0]; norm_num
          · have h := hper y ⟨hy0, hy⟩
            have hle1 : Fk (y + 1 / 2) ≤ 1 := by
              have := Fk.mono (show y + 1 / 2 ≤ 1 by linarith)
              rwa [hFk1' 1 (le_refl _)] at this
            linarith
        have hsubG1 : ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ) =
            (1 / 4 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) * (G1 u : ℂ) := by
          have hcomp := intervalIntegral.integral_comp_div
            (f := fun y : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ))
            (a := 0) (b := 1) (c := (2 : ℝ)) (by norm_num)
          rw [zero_div, Complex.real_smul, Complex.ofReal_ofNat] at hcomp
          have hcongr_ae : ∫ u in (0 : ℝ)..(1 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((u / 2 : ℝ) : ℂ))) * (Fk (u / 2) : ℂ) =
              ∫ u in (0 : ℝ)..(1 : ℝ),
              (1 / 2 : ℂ) * (Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) * (G1 u : ℂ)) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by rw [ae_iff]; simp
            filter_upwards [hne1] with u hu hmem
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
            have hlt1 : u < 1 := lt_of_le_of_ne hmem.2 hu
            have hG1_eq : G1 u = 2 * Fk (u / 2) := min_eq_right (hFk_half_le (u / 2) (by linarith))
            rw [hG1_eq]
            have hexp : -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((u / 2 : ℝ) : ℂ)) =
                -(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ)) := by push_cast; ring
            rw [hexp]; push_cast; ring
          rw [hcongr_ae, intervalIntegral.integral_const_mul] at hcomp
          linear_combination -(1 / 2 : ℂ) * hcomp
        have htail_exp : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) * ((1 / 2 : ℂ) *
              ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))) =
            (1 / 2 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) -
            (1 / 2 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ))) := by
          rcases eq_or_ne η 0 with rfl | hη0
          · simp
          · let c : ℂ := -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ))
            have hc_ne : c ≠ 0 := by
              dsimp [c]; push_cast
              have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
              exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero)
                (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hη0)))
            have hftc := integral_exp_mul_eq hc_ne (0 : ℝ) (1 / 2)
            have hrew : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) =
                (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - 1) / c := by
              simpa [c, neg_mul] using hftc
            rw [hrew]
            have hneg_c : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) = -c := by dsimp [c]; ring
            have hcancel : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                ((1 / 2 : ℂ) * ((Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - 1) / c))) =
                -(1 / 2 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                  (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - 1) := by
              rw [hneg_c]; field_simp [hc_ne]
            rw [hcancel, mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
            have h2e : -(2 * Real.pi * Complex.I * (η : ℂ)) + c * ((1 / 2 : ℝ) : ℂ) =
                -(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ)) := by
              dsimp [c]; push_cast; ring
            rw [h2e]; ring
        have hcomb : (1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ))) +
            (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
              ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
               Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
                 (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))) =
            ((1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2) *
              ((1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (1 : ℂ))) +
               (2 * Real.pi * Complex.I * (η : ℂ)) *
                 ∫ u in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) * (G1 u : ℂ)) := by
          have hexp2 : Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (1 : ℂ))) =
              Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have h1' : (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
              ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
               Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
                ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
                 (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))) =
              (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) * (1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) *
                (∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))) * (Fk y : ℂ)) +
              (2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ)) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) * ((1 / 2 : ℂ) *
                  ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (y : ℂ))))) := by ring
          rw [h1', hsubG1, htail_exp, hexp2]
          push_cast; ring
        simpa using hcomb
      -- Now multiply hF_scale and hG_scale, cancel (1 + exp(-2π i η)) / 2 away from half-integers, extend by continuity!
      have hprod_id : ∀ η : ℝ,
          ((1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2) *
            (fourierM F1.measure η * fourierM G1.measure η) =
          ((1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2) *
            ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ))) := by
        intro η
        have hL : ((1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2) *
            (fourierM F1.measure η * fourierM G1.measure η) =
            fourierM Fk.measure (2 * η) * fourierM Gk.measure (2 * η) := by
          rw [hF_scale η, hG_scale η]; ring
        rw [hL, hconvk (2 * η)]
        -- Split ∫_0^1 exp(-4π i η t) dt = ∫_0^{1/2} + ∫_{1/2}^1 = ((1 + exp(-2π i η))/2) * ∫_0^1 exp(-2π i η u) du!
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
            ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        have hcomp2 := intervalIntegral.integral_comp_add_right
          (fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (t : ℂ))))
          (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
        have hb1 : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
        have hb2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [hb1, hb2] at hcomp2
        rw [← hcomp2]
        have hfac : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((t + 1 / 2 : ℝ) : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (t : ℂ))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hfac]
        have hdiv := intervalIntegral.integral_comp_div
          (f := fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * (t : ℂ))))
          (a := 0) (b := 1) (c := (2 : ℝ)) (by norm_num)
        rw [zero_div, Complex.real_smul, Complex.ofReal_ofNat] at hdiv
        have hrew : ∫ u in (0 : ℝ)..(1 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * η : ℝ) : ℂ) * ((u / 2 : ℝ) : ℂ))) =
            ∫ u in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) :=
          intervalIntegral.integral_congr fun u _ => by congr 1; push_cast; ring
        rw [hrew] at hdiv
        rw [hdiv]; ring
      -- Cancel (1 + exp(-2π i η))/2 when nonzero, and extend by continuity to all η : ℝ!
      haveI : IsFiniteMeasure F1.measure := ⟨by
        obtain ⟨_, _, hu, _⟩ := stieltjes_measure_support (by norm_num : (0 : ℝ) < 1) (by norm_num) hF1_0 hF1_1'
        rw [hu]; simp⟩
      haveI : IsFiniteMeasure G1.measure := ⟨by
        obtain ⟨_, _, hu, _⟩ := stieltjes_measure_support (by norm_num : (0 : ℝ) < 1) (by norm_num) hG1_0 hG1_1'
        rw [hu]; simp⟩
      have hcontL : Continuous (fun η : ℝ => fourierM F1.measure η * fourierM G1.measure η) := by
        have hc : ∀ (m : Measure ℝ) [IsFiniteMeasure m], Continuous (fourierM m) := fun m _ =>
          MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ))
            (fun ξ => (by fun_prop : Continuous _).aestronglyMeasurable)
            (fun ξ => Eventually.of_forall fun x => by
              have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
                  ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [hrew, Complex.norm_exp_ofReal_mul_I])
            (integrable_const _) (Eventually.of_forall fun x => by fun_prop)
        exact (hc F1.measure).mul (hc G1.measure)
      have hcontR : Continuous (fun η : ℝ => ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)))) := by
        have heq : (fun η : ℝ => ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)))) =
            fourierM (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          ext η; unfold fourierM; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [heq]
        exact MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ))
          (fun ξ => (by fun_prop : Continuous _).aestronglyMeasurable)
          (fun ξ => Eventually.of_forall fun x => by
            have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
                ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I])
          (integrable_const _) (Eventually.of_forall fun x => by fun_prop)
      intro η
      -- Approach η by points where 1 + exp(-2π i t) ≠ 0 (if 1 + exp(-2π i η) = 0, then for any small 0 < δ < 1/4, 1 + exp(-2π i (η + δ)) ≠ 0!)
      have hex : ∀ n : ℕ, ∃ t : ℝ, |t - η| < 1 / ((n : ℝ) + 1) ∧
          (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) / 2 ≠ 0 := by
        intro n
        by_cases h0 : (1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ)))) / 2 ≠ 0
        · exact ⟨η, by simp; positivity, h0⟩
        · push_neg at h0
          have heq_neg1 : Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) = -1 := by
            have : 1 + Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) = 0 := by
              have := congrArg (· * (2 : ℂ)) h0; simpa using this
            linear_combination this
          let δ : ℝ := 1 / (4 * ((n : ℝ) + 1))
          refine ⟨η + δ, by dsimp [δ]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith), ?_⟩
          intro h1
          have heq2 : Complex.exp (-(2 * Real.pi * Complex.I * ((η + δ : ℝ) : ℂ))) = -1 := by
            have : 1 + Complex.exp (-(2 * Real.pi * Complex.I * ((η + δ : ℝ) : ℂ))) = 0 := by
              have := congrArg (· * (2 : ℂ)) h1; simpa using this
            linear_combination this
          have hmul : Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (δ : ℂ))) = -1 := by
            rw [← Complex.exp_add]; convert heq2 using 2; push_cast; ring
          rw [heq_neg1] at hmul
          have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (δ : ℂ))) = 1 := by linear_combination -hmul
          rw [Complex.exp_eq_one_iff] at hexp1
          obtain ⟨m, hm⟩ := hexp1
          have hre : -(2 * Real.pi * Complex.I * (δ : ℂ)) = ((-(2 * Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have hrhs : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hre, hrhs] at hm
          have hIm := congrArg Complex.im hm
          simp only [Complex.mul_I_im, Complex.ofReal_re] at hIm
          have hm_eq : (m : ℝ) = -δ := by nlinarith [Real.pi_pos]
          have hδ_lt : 0 < δ ∧ δ < 1 := ⟨by dsimp [δ]; positivity, by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith⟩
          have hm_lt0 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
          have hm_neg : (m : ℤ) ≤ -1 := by omega
          have : (m : ℝ) ≤ -1 := by exact_mod_cast hm_neg
          linarith
      let tn : ℕ → ℝ := fun n => Classical.choose (hex n)
      have htn_lim : Tendsto tn atTop (nhds η) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 := (Classical.choose_spec (hex n)).1
        have h2 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          have := (div_lt_iff₀ hε).mp this; nlinarith
        linarith
      have heq_n : ∀ n, fourierM F1.measure (tn n) * fourierM G1.measure (tn n) =
          ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((tn n : ℝ) : ℂ) * (t : ℂ))) :=
        fun n => mul_left_cancel₀ (Classical.choose_spec (hex n)).2 (hprod_id (tn n))
      have hl1 : Tendsto (fun n => fourierM F1.measure (tn n) * fourierM G1.measure (tn n)) atTop
          (nhds (fourierM F1.measure η * fourierM G1.measure η)) :=
        hcontL.tendsto η |>.comp htn_lim
      have hl2 : Tendsto (fun n => ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * ((tn n : ℝ) : ℂ) * (t : ℂ)))) atTop
          (nhds (∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ))))) :=
        hcontR.tendsto η |>.comp htn_lim
      exact tendsto_nhds_unique (hl1.congr heq_n) hl2
    refine ⟨F1, G1, r1, hr1_lo, hr1_hi, hF1_0, hF1_1, hF1_lt, hG1_0, hG1_1, hG1_lt, hconv1, hbound1, ?_⟩
    dsimp [r1]; rw [pow_succ']; linear_combination -2 * hreck

/-! ### Part 6: Exact Endpoint Asymptotics (`exact_endpoint_asymptotics`) -/

/-- Empirical step-function CDF of `S ∩ [0, N]` scaled to `[0, 1]`. -/
def empiricalCDF (S : Set ℕ) (N : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if 1 ≤ x then 1 else (count S ⌊x * (N : ℝ)⌋₊ : ℝ) / (count S N : ℝ)

lemma empiricalCDF_mono {S : Set ℕ} {N : ℕ} (h0 : 0 ∈ S) : Monotone (empiricalCDF S N) := by
  intro x y hxy
  unfold empiricalCDF
  have hpos : (0 : ℝ) < (count S N : ℝ) := by
    exact_mod_cast count_pos_of_mem h0 (Nat.zero_le N)
  split_ifs with hx0 hy0 hy1 hx1 hx1' hy1'
  · exact le_refl 0
  · norm_num
  · positivity
  · linarith
  · exact le_refl 1
  · linarith
  · linarith
  · rw [div_le_one hpos]
    have hfl : ⌊x * (N : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
    exact_mod_cast count_mono S hfl
  · gcongr
    exact count_mono S (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg N)))

lemma empiricalCDF_bounds {S : Set ℕ} {N : ℕ} (h0 : 0 ∈ S) (x : ℝ) :
    0 ≤ empiricalCDF S N x ∧ empiricalCDF S N x ≤ 1 := by
  unfold empiricalCDF
  have hpos : (0 : ℝ) < (count S N : ℝ) := by
    exact_mod_cast count_pos_of_mem h0 (Nat.zero_le N)
  split_ifs with h1 h2
  · exact ⟨le_refl 0, by norm_num⟩
  · exact ⟨by norm_num, le_refl 1⟩
  · refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
    have hfl : ⌊x * (N : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
    exact_mod_cast count_mono S hfl

/-- Explicit integration-by-parts formula for `empiricalCDF`:
`exp(-2π i ξ) + 2π i ξ ∫_0^1 exp(-2π i ξ y) empiricalCDF S N y dy = (1 / S(N)) ∑_{a ∈ S ∩ [0, N]} exp(-2π i ξ a / N)`. -/
lemma empiricalCDF_fourier_sum {S : Set ℕ} {N : ℕ} (h0 : 0 ∈ S) (hN : 1 ≤ N) (ξ : ℝ) :
    letI := Classical.decPred (· ∈ S)
    Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) +
      (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ∫ y in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (empiricalCDF S N y : ℂ) =
      (1 / (count S N : ℂ)) *
        ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * ((a : ℝ) / (N : ℝ) : ℂ))) := by
  classical
  have hS_pos : (0 : ℕ) < count S N := count_pos_of_mem h0 (Nat.zero_le N)
  have hS_ne : (count S N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Express empiricalCDF S N y on [0, 1) as (1 / count S N) * ∑_{a ∈ S ∩ [0, N]} 1_{a/N ≤ y}
  have hstep_ae : ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
      (empiricalCDF S N y : ℂ) =
      (1 / (count S N : ℂ)) * ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
        if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0 := by
    have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with y hy hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    have hy0 : 0 ≤ y := le_of_lt hmem.1
    have hy1 : y < 1 := lt_of_le_of_ne hmem.2 hy
    unfold empiricalCDF
    rw [if_neg (by linarith), if_neg (by linarith)]
    push_cast
    rw [div_eq_mul_inv, mul_comm, one_div]
    congr 1
    -- Show count S ⌊y * N⌋₊ = card of a ∈ S ∩ [0, N] with a/N ≤ y!
    unfold count
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    have heq_set : ((Finset.range (N + 1)).filter (· ∈ S)).filter (fun a : ℕ => (a : ℝ) / (N : ℝ) ≤ y) =
        (Finset.range (⌊y * (N : ℝ)⌋₊ + 1)).filter (· ∈ S) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, ha⟩, hle⟩
        have ha_le : (a : ℝ) ≤ y * (N : ℝ) := (div_le_iff₀ hN_pos).mp hle
        exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor ha_le), ha⟩
      · rintro ⟨hlt, ha⟩
        have ha_le_fl : a ≤ ⌊y * (N : ℝ)⌋₊ := Nat.lt_succ_iff.mp hlt
        have ha_r : (a : ℝ) ≤ y * (N : ℝ) := le_trans (by exact_mod_cast ha_le_fl) (Nat.floor_le (by positivity))
        have haN : a ≤ N := by
          have : (a : ℝ) < (N : ℝ) := by nlinarith
          exact le_of_lt (by exact_mod_cast this)
        exact ⟨⟨by omega, ha⟩, (div_le_iff₀ hN_pos).mpr ha_r⟩
    rw [heq_set]
    simp [Finset.sum_filter]
  -- Substitute hstep_ae into the integral and swap finite sum and integral!
  have hcongr : ∫ y in (0 : ℝ)..(1 : ℝ),
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (empiricalCDF S N y : ℂ) =
      (1 / (count S N : ℂ)) * ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
        ∫ y in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
            (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) := by
    have h1 : ∫ y in (0 : ℝ)..(1 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (empiricalCDF S N y : ℂ) =
        ∫ y in (0 : ℝ)..(1 : ℝ),
          (1 / (count S N : ℂ)) * ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
              (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hstep_ae] with y hy hmem
      rw [hy hmem, ← mul_assoc, mul_comm (Complex.exp _) (1 / (count S N : ℂ)), mul_assoc, Finset.mul_sum]
    rw [h1, intervalIntegral.integral_const_mul, integral_finset_sum']
    intro a _
    have hmeas : Measurable (fun y : ℝ => if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) :=
      Measurable.ite (measurableSet_Ici) measurable_const measurable_const
    refine intervalIntegrable_of_bound ((by fun_prop : Continuous _).aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
      1 (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) =
        ((-(2 * Real.pi * ξ * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I, one_mul]
    split_ifs <;> simp
  rw [hcongr]
  -- Evaluate each term: (2π i ξ) * ∫_{(a/N)..1} exp(-2π i ξ y) dy = exp(-2π i ξ a/N) - exp(-2π i ξ)!
  have hterm : ∀ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
      (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ∫ y in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
            (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * ((a : ℝ) / (N : ℝ) : ℂ))) -
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) := by
    intro a ha
    have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have ha_div : 0 ≤ (a : ℝ) / (N : ℝ) ∧ (a : ℝ) / (N : ℝ) ≤ 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast ha_le)⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · -- Integral on [0, 1] of 1_{a/N ≤ y} * exp(...) equals integral on [a/N, 1] of exp(...)
      have hint_eq : ∫ y in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
            (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) =
          ∫ y in ((a : ℝ) / (N : ℝ))..(1 : ℝ),
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le ha_div.2]
        have h1 : ∫ y in Set.Ioc (0 : ℝ) 1,
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
              (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0) =
            ∫ y in Set.Ioc (0 : ℝ) 1,
              Set.indicator (Set.Ici ((a : ℝ) / (N : ℝ)))
                (fun y => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)))) y := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          simp [Set.indicator]
        rw [h1, setIntegral_indicator measurableSet_Ici]
        have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici ((a : ℝ) / (N : ℝ)) =
            Set.Ioc ((a : ℝ) / (N : ℝ)) 1 ∪ (if 0 < (a : ℝ) / (N : ℝ) then {(a : ℝ) / (N : ℝ)} else ∅) := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_union]
          split_ifs with hpos_a
          · simp only [Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨_, hy1⟩, hge⟩; rcases eq_or_lt_of_le hge with rfl | hgt
              · exact Or.inr rfl
              · exact Or.inl ⟨hgt, hy1⟩
            · rintro (⟨hgt, hy1⟩ | rfl)
              · exact ⟨⟨lt_trans hpos_a hgt, hy1⟩, le_of_lt hgt⟩
              · exact ⟨⟨hpos_a, ha_div.2⟩, le_refl _⟩
          · simp only [Set.mem_empty_iff_false, or_false]
            have ha0 : (a : ℝ) / (N : ℝ) = 0 := le_antisymm (not_lt.mp hpos_a) ha_div.1
            rw [ha0]
            exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, le_of_lt h1⟩⟩
        rw [hinter]
        have hnull : volume (if 0 < (a : ℝ) / (N : ℝ) then {((a : ℝ) / (N : ℝ))} else ∅) = 0 := by
          split_ifs <;> simp
        refine MeasureTheory.setIntegral_congr_set ?_
        rw [MeasureTheory.ae_eq_set]
        exact ⟨measure_mono_null (fun x hx => hx.1.resolve_left hx.2) hnull,
               measure_mono_null (fun x hx => absurd (Or.inl hx.1) hx.2) measure_empty⟩
      rw [hint_eq]
      let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
      have hc_ne : c ≠ 0 := by
        dsimp [c]
        have h1' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1' Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ))
      have hftc := integral_exp_mul_eq hc_ne ((a : ℝ) / (N : ℝ)) (1 : ℝ)
      have hrew : ∫ y in ((a : ℝ) / (N : ℝ))..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) =
          (Complex.exp (c * (1 : ℂ)) - Complex.exp (c * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ))) / c := by
        simpa [c, neg_mul] using hftc
      rw [hrew]
      have hneg_c : (2 * Real.pi * Complex.I * (ξ : ℂ)) = -c := by dsimp [c]; ring
      have hlhs : (2 * Real.pi * Complex.I * (ξ : ℂ)) *
          ((Complex.exp (c * (1 : ℂ)) - Complex.exp (c * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ))) / c) =
          -(Complex.exp (c * (1 : ℂ)) - Complex.exp (c * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
        rw [hneg_c, neg_mul, mul_div_cancel₀ _ hc_ne]
      rw [hlhs]
      have he1 : c * (1 : ℂ) = -(2 * Real.pi * Complex.I * (ξ : ℂ)) := by dsimp [c]; ring
      have he2 : c * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ) = -(2 * Real.pi * Complex.I * (ξ : ℂ) * ((a : ℝ) / (N : ℝ) : ℂ)) := by
        dsimp [c]; push_cast; ring
      rw [he1, he2]; ring
  have hmul_sum : (2 * Real.pi * Complex.I * (ξ : ℂ)) *
      ((1 / (count S N : ℂ)) * ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
        ∫ y in (0 : ℝ)..(1 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) *
            (if (a : ℝ) / (N : ℝ) ≤ y then (1 : ℂ) else 0)) =
      (1 / (count S N : ℂ)) * ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ S),
        (Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * ((a : ℝ) / (N : ℝ) : ℂ))) -
         Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)))) := by
    rw [← mul_assoc, mul_comm (2 * Real.pi * Complex.I * (ξ : ℂ)) (1 / (count S N : ℂ)),
        mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl hterm
  rw [hmul_sum, Finset.sum_sub_distrib, Finset.sum_const]
  have hcard : ((Finset.range (N + 1)).filter (· ∈ S)).card = count S N := rfl
  rw [hcard, nsmul_eq_mul, mul_sub, show (1 / (count S N : ℂ)) * ((count S N : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) by field_simp [hS_ne]]
  ring

set_option maxHeartbeats 800000 in
/-- Part 6a: From `fourierM F.measure ξ * fourierM G.measure ξ = ∫_0^1 exp(-2π i ξ t) dt` and
`F(1 - α) = 1`, `G(α) = 1` (`0 < α < 1`), deduce `convM F.measure G.measure = volume|_{[0,1]}`
and strict endpoint bounds `∀ x < α, G x < 1` and `∀ x < 1 - α, F x < 1`. -/
private lemma convM_eq_vol_unit_strict {F G : StieltjesFunction ℝ} {α : ℝ}
    (hα_lo : 0 < α) (hα_hi : α < 1)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hF0 : ∀ x < 0, F x = 0) (hF1' : ∀ x ≥ 1, F x = 1)
    (hGb : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hG0 : ∀ x < 0, G x = 0) (hG1' : ∀ x ≥ 1, G x = 1)
    (hF_at_1α : ∀ x ≥ 1 - α, F x = 1) (hG_at_α : ∀ x ≥ α, G x = 1)
    (hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))) :
    (∀ x < α, G x < 1) ∧ (∀ x < 1 - α, F x < 1) := by
  have hFG_vol : convM F.measure G.measure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    obtain ⟨hF_Iio, _, hF_u, _⟩ := stieltjes_measure_support (by norm_num : (0 : ℝ) < 1) (by norm_num) hF0 hF1'
    obtain ⟨hG_Iio, _, hG_u, _⟩ := stieltjes_measure_support (by norm_num : (0 : ℝ) < 1) (by norm_num) hG0 hG1'
    have : IsFiniteMeasure F.measure := ⟨by rw [hF_u]; simp⟩
    have : IsFiniteMeasure G.measure := ⟨by rw [hG_u]; simp⟩
    have : IsFiniteMeasure (convM F.measure G.measure) := by unfold convM; infer_instance
    have hconv_Iio : (convM F.measure G.measure) (Set.Iio 0) = 0 := by
      rw [convM, Measure.map_apply measurable_add_prod measurableSet_Iio]
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio 0 ⊆ Set.Iio 0 ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Iio 0 := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; linarith
      exact measure_mono_null hpre (measure_union_null (by rw [Measure.prod_prod, hF_Iio, zero_mul]) (by rw [Measure.prod_prod, hG_Iio, mul_zero]))
    have hconv_Ioi : (convM F.measure G.measure) (Set.Ioi 1) = 0 := by
      rw [convM, Measure.map_apply measurable_add_prod measurableSet_Ioi]
      have hF_c : F.measure (Set.Iic (1 - α))ᶜ = 0 := by
        obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support (by linarith : (0 : ℝ) < 1 - α) (by norm_num) hF0 hF_at_1α
        simpa using h1
      have hG_c : G.measure (Set.Iic α)ᶜ = 0 := by
        obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support (by linarith : (0 : ℝ) < α) (by norm_num) hG0 hG_at_α
        simpa using h1
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioi 1 ⊆ (Set.Iic (1 - α))ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Iic α)ᶜ := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_Iic, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; linarith
      exact measure_mono_null hpre (measure_union_null (by rw [Measure.prod_prod, hF_c, zero_mul]) (by rw [Measure.prod_prod, hG_c, mul_zero]))
    let H := cdfOfMeasure (convM F.measure G.measure)
    have hH_meas := cdfOfMeasure_measure_eq hconv_Iio
    have hH0 : ∀ x < 0, H x = 0 := fun x hx => by
      dsimp [H, cdfOfMeasure]; rw [measure_mono_null (fun t ht => lt_of_le_of_lt ht hx) hconv_Iio]; simp
    have hH1 : ∀ x ≥ 1, H x = 1 := fun x hx => by
      dsimp [H, cdfOfMeasure]
      have htot : (convM F.measure G.measure) Set.univ = 1 := by
        rw [convM, Measure.map_apply measurable_add_prod MeasurableSet.univ,
            Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, hF_u, hG_u]; simp
      have hc : (convM F.measure G.measure) (Set.Iic x)ᶜ = 0 :=
        measure_mono_null (fun t ht => lt_of_le_of_lt hx (not_le.mp ht)) hconv_Ioi
      have hpart := measure_add_measure_compl (μ := convM F.measure G.measure) (s := Set.Iic x) measurableSet_Iic
      rw [hc, add_zero, htot] at hpart; rw [hpart]; simp
    let Hs := shiftStieltjes H (1 / 2)
    have hHs0 : ∀ x < -1 / 2, Hs x = 0 := fun x hx => hH0 (x + 1 / 2) (by linarith)
    have hHs1 : ∀ x ≥ 1 / 2, Hs x = 1 := fun x hx => hH1 (x + 1 / 2) (by linarith)
    have hHsf : ∀ k : ℤ, k ≠ 0 → fourierM Hs.measure k = 0 := fun k hk => by
      rw [fourierM_shiftStieltjes (by norm_num : (0 : ℝ) < 1) (by norm_num) hH0 hH1 (1 / 2) (k : ℝ),
          hH_meas, fourierM_convM, hconv (k : ℝ)]
      have h1 := integral_exp_int_eq_zero (k := -k) (neg_ne_zero.mpr hk) 0
      have h2 : (0 : ℝ) + 1 = 1 := by ring
      rw [h2] at h1
      have h3 : ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = 0 := by
        simpa [neg_mul, mul_neg] using h1
      simp only [Complex.ofReal_intCast]
      rw [h3, mul_zero]
    have hHs_eq := stieltjes_eq_lebesgue_of_fourier_zero hHs0 hHs1 hHsf
    have hH_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x = x := fun x hx => by
      have := hHs_eq (x - 1 / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp [Hs, shiftStieltjes] at this; ring_nf at this; linarith
    rw [← hH_meas]
    apply Measure.ext_of_Ioc
    intro u v huv
    rw [StieltjesFunction.measure_Ioc, Measure.restrict_apply measurableSet_Ioc]
    have hval : ∀ x, H x = max 0 (min 1 x) := fun x => by
      rcases lt_or_ge x 0 with h | h
      · rw [hH0 x h]; symm; rw [max_eq_left_iff]; exact le_trans (min_le_right _ _) (le_of_lt h)
      · rcases le_or_gt x 1 with h2 | h2
        · rw [hH_eq x ⟨h, h2⟩, min_eq_right h2, max_eq_right h]
        · rw [hH1 x (le_of_lt h2), min_eq_left (le_of_lt h2), max_eq_right (by norm_num)]
    rw [hval u, hval v]
    have hinter : Set.Ioc u v ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc (max u 0) (min v 1) ∪ (if u < 0 ∧ 0 ≤ v then {(0 : ℝ)} else ∅) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_union,
        Set.mem_singleton_iff]
      split_ifs with h
      · constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; rcases eq_or_lt_of_le h3 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨max_lt h1 hlt, le_min h2 h4⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩,
                   ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1), le_trans h2 (min_le_right _ _)⟩⟩
          · exact ⟨⟨h.1, h.2⟩, ⟨le_refl _, by norm_num⟩⟩
      · simp only [Set.mem_empty_iff_false, or_false]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          have h3' : 0 < x := by rcases eq_or_lt_of_le h3 with rfl | hlt; exact absurd ⟨h1, h2⟩ h; exact hlt
          exact ⟨max_lt h1 h3', le_min h2 h4⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩,
                 ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) h1), le_trans h2 (min_le_right _ _)⟩⟩
    rw [hinter]
    have hnull_pt : volume (if u < 0 ∧ 0 ≤ v then {(0 : ℝ)} else ∅) = 0 := by split_ifs <;> simp
    have hadd_le : volume (Set.Ioc (max u 0) (min v 1) ∪ (if u < 0 ∧ 0 ≤ v then {(0 : ℝ)} else ∅)) =
        volume (Set.Ioc (max u 0) (min v 1)) :=
      le_antisymm (le_trans (measure_union_le _ _) (by rw [hnull_pt, add_zero])) (measure_mono Set.subset_union_left)
    rw [hadd_le, Real.volume_Ioc]
    rcases le_or_gt (max u 0) (min v 1) with hle | hgt
    · congr 1
      have hu_le : u ≤ 1 := le_trans (le_max_left _ _) (le_trans hle (min_le_right _ _))
      have hv_ge : 0 ≤ v := le_trans (le_max_right _ _) (le_trans hle (min_le_left _ _))
      have h1 : max 0 (min 1 v) = min v 1 := by
        rcases le_or_gt v 1 with h | h
        · rw [min_eq_right h, max_eq_right hv_ge, min_eq_left h]
        · rw [min_eq_left (le_of_lt h), max_eq_right (by norm_num), min_eq_right (le_of_lt h)]
      have h2 : max 0 (min 1 u) = max u 0 := by
        rcases le_or_gt u 0 with h | h
        · rw [min_eq_right (by linarith), max_eq_left h, max_eq_right h]
        · rw [min_eq_right hu_le, max_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      rw [h1, h2]
    · have hle0 : min v 1 - max u 0 ≤ 0 := by linarith
      have hlhs0 : max 0 (min 1 v) - max 0 (min 1 u) = 0 := by
        rcases lt_or_ge v 0 with hv | hv
        · have hu : u < 0 := lt_trans huv hv
          rw [min_eq_right (by linarith), max_eq_left (le_of_lt hv),
              min_eq_right (by linarith), max_eq_left (le_of_lt hu), sub_self]
        · have hu : 1 < u := by
            by_contra hule; push Not at hule
            exact absurd (max_le (le_min (le_of_lt huv) hule) (le_min hv (by norm_num))) (not_le.mpr hgt)
          have hv2 : 1 < v := lt_trans hu huv
          rw [min_eq_left (le_of_lt hv2), max_eq_right (by norm_num),
              min_eq_left (le_of_lt hu), max_eq_right (by norm_num), sub_self]
      rw [hlhs0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle0]
  have hG_lt : ∀ x < α, G x < 1 := by
    intro x hx
    by_contra hge; push Not at hge
    have hGx1 : ∀ t ≥ x, G t = 1 := fun t ht => le_antisymm (hGb t).2 (le_trans hge (G.mono ht))
    have hG_c : G.measure (Set.Iic x)ᶜ = 0 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · exfalso; have := hG0 x hx0; linarith
      · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
            ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
            exact ⟨fun ht => by obtain ⟨n, hn⟩ := exists_nat_gt t; exact ⟨n, ht, by push_cast; linarith⟩,
                   fun ⟨_, h1, _⟩ => h1⟩
          rw [Set.compl_Iic, hunion, measure_iUnion_null_iff]
          intro n; rw [StieltjesFunction.measure_Ioc, hGx1 _ (by positivity), hGx1 0 (le_refl _), sub_self, ENNReal.ofReal_zero]
        · obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support hx_pos (by norm_num) hG0 hGx1
          simpa using h1
    have hF_c : F.measure (Set.Iic (1 - α))ᶜ = 0 := by
      obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support (by linarith : (0 : ℝ) < 1 - α) (by norm_num) hF0 hF_at_1α
      simpa using h1
    have hnull : (convM F.measure G.measure) (Set.Ioc (1 - α + x) 1) = 0 := by
      rw [convM, Measure.map_apply measurable_add_prod measurableSet_Ioc]
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioc (1 - α + x) 1 ⊆
          (Set.Iic (1 - α))ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Iic x)ᶜ := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_union, Set.mem_prod,
          Set.mem_compl_iff, Set.mem_Iic, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; linarith
      exact measure_mono_null hpre (measure_union_null (by rw [Measure.prod_prod, hF_c, zero_mul]) (by rw [Measure.prod_prod, hG_c, mul_zero]))
    rw [hFG_vol, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Set.Ioc (1 - α + x) 1 ⊆ Set.Icc (0 : ℝ) 1 from fun t ht => ⟨by linarith [ht.1, show 0 ≤ x by by_contra h; push Not at h; linarith [hG0 x h]], ht.2⟩),
        Real.volume_Ioc] at hnull
    have hpos : 0 < 1 - (1 - α + x) := by linarith
    exact absurd hnull (ENNReal.ofReal_pos.mpr hpos).ne'
  have hF_lt : ∀ x < 1 - α, F x < 1 := by
    intro x hx
    by_contra hge; push Not at hge
    have hFx1 : ∀ t ≥ x, F t = 1 := fun t ht => le_antisymm (hFb t).2 (le_trans hge (F.mono ht))
    have hF_c : F.measure (Set.Iic x)ᶜ = 0 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · exfalso; have := hF0 x hx0; linarith
      · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
            ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
            exact ⟨fun ht => by obtain ⟨n, hn⟩ := exists_nat_gt t; exact ⟨n, ht, by push_cast; linarith⟩,
                   fun ⟨_, h1, _⟩ => h1⟩
          rw [Set.compl_Iic, hunion, measure_iUnion_null_iff]
          intro n; rw [StieltjesFunction.measure_Ioc, hFx1 _ (by positivity), hFx1 0 (le_refl _), sub_self, ENNReal.ofReal_zero]
        · obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support hx_pos (by norm_num) hF0 hFx1
          simpa using h1
    have hG_c : G.measure (Set.Iic α)ᶜ = 0 := by
      obtain ⟨_, h1, _, _⟩ := stieltjes_measure_support (by linarith : (0 : ℝ) < α) (by norm_num) hG0 hG_at_α
      simpa using h1
    have hnull : (convM F.measure G.measure) (Set.Ioc (x + α) 1) = 0 := by
      rw [convM, Measure.map_apply measurable_add_prod measurableSet_Ioc]
      have hpre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioc (x + α) 1 ⊆
          (Set.Iic x)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Iic α)ᶜ := by
        intro p hp; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_union, Set.mem_prod,
          Set.mem_compl_iff, Set.mem_Iic, Set.mem_univ, and_true, true_and] at hp ⊢
        by_contra hnot; push Not at hnot; linarith
      exact measure_mono_null hpre (measure_union_null (by rw [Measure.prod_prod, hF_c, zero_mul]) (by rw [Measure.prod_prod, hG_c, mul_zero]))
    rw [hFG_vol, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (show Set.Ioc (x + α) 1 ⊆ Set.Icc (0 : ℝ) 1 from fun t ht => ⟨by linarith [ht.1, show 0 ≤ x by by_contra h; push Not at h; linarith [hF0 x h]], ht.2⟩),
        Real.volume_Ioc] at hnull
    have hpos : 0 < 1 - (x + α) := by linarith
    exact absurd hnull (ENNReal.ofReal_pos.mpr hpos).ne'
  exact ⟨hG_lt, hF_lt⟩

set_option maxHeartbeats 800000 in
/-- Part 6a2: Empirical Fourier convolution limit for a subsequence `Mseq ∘ ψ → ∞` of
exact-excess levels with bounded crossings and pointwise convergence of `empiricalCDF`. -/
private lemma empirical_fourier_conv_limit {X Y : Set ℕ} {L : ℤ} {n₀ N_κ C_const : ℕ}
    (h0X : 0 ∈ X) (h0Y : 0 ∈ Y)
    (hrXY : ∀ n ≥ n₀, rep X Y n = 1)
    (Mseq ψ : ℕ → ℕ)
    (hM_ge : ∀ j, max n₀ (max N_κ 10) ≤ Mseq j)
    (hM_L : ∀ j, (count X (Mseq j) * count Y (Mseq j) : ℤ) - Mseq j = L)
    (hM_cross : ∀ j, crossing X Y (Mseq j) ≤ C_const)
    (hMψ_top : Tendsto (fun n => Mseq (ψ n)) atTop atTop)
    {F G : StieltjesFunction ℝ}
    (hF0 : ∀ x < 0, F x = 0) (hF1' : ∀ x ≥ 1, F x = 1)
    (hG0 : ∀ x < 0, G x = 0) (hG1' : ∀ x ≥ 1, G x = 1)
    (hF_conv : ∀ x : ℝ, ContinuousAt F x → Tendsto (fun n => empiricalCDF X (Mseq (ψ n)) x) atTop (nhds (F x)))
    (hG_conv : ∀ x : ℝ, ContinuousAt G x → Tendsto (fun n => empiricalCDF Y (Mseq (ψ n)) x) atTop (nhds (G x)))
    (ξ : ℝ) :
    fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) := by
  letI := Classical.decPred (· ∈ X)
  letI := Classical.decPred (· ∈ Y)
  let e : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)))
  have hF_lim : Tendsto (fun n => (1 / (count X (Mseq (ψ n)) : ℂ)) *
      ∑ a ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ X), e ((a : ℝ) / (Mseq (ψ n) : ℝ)))
      atTop (nhds (fourierM F.measure ξ)) := by
    rw [fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hF0 hF1' ξ]
    have hrew : ∀ n, (1 / (count X (Mseq (ψ n)) : ℂ)) *
        ∑ a ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ X), e ((a : ℝ) / (Mseq (ψ n) : ℝ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) +
          (2 * Real.pi * Complex.I * (ξ : ℂ)) *
            ∫ y in (0 : ℝ)..(1 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (empiricalCDF X (Mseq (ψ n)) y : ℂ) := fun n => by
      have hM1 : 1 ≤ Mseq (ψ n) := by have := hM_ge (ψ n); omega
      have hs := (empiricalCDF_fourier_sum (N := Mseq (ψ n)) h0X hM1 ξ).symm
      rw [← hs]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [e]
      rw [Complex.ofReal_div]
    simp_rw [hrew]
    simp only [Complex.ofReal_one, one_mul, mul_one]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hmeas : Measurable (empiricalCDF X (Mseq (ψ n))) := (empiricalCDF_mono h0X).measurable
      exact ((by fun_prop : Continuous _).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
    · intro n; refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrew' : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) =
          ((-(2 * Real.pi * ξ * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew', Complex.norm_exp_ofReal_mul_I, one_mul,
          abs_of_nonneg (empiricalCDF_bounds h0X y).1]
      exact (empiricalCDF_bounds h0X y).2
    · have hae_cont : ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ContinuousAt F y := by
        rw [ae_iff]
        have hnull : volume {y : ℝ | ¬ ContinuousAt F y} = 0 :=
          F.mono.countable_not_continuousAt.measure_zero volume
        exact le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq hnull)) zero_le
      filter_upwards [hae_cont] with y hy
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hF_conv y hy))
  have hG_lim : Tendsto (fun n => (1 / (count Y (Mseq (ψ n)) : ℂ)) *
      ∑ b ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ Y), e ((b : ℝ) / (Mseq (ψ n) : ℝ)))
      atTop (nhds (fourierM G.measure ξ)) := by
    rw [fourierM_stieltjes_ibp (by norm_num : (0 : ℝ) < 1) (by norm_num) hG0 hG1' ξ]
    have hrew : ∀ n, (1 / (count Y (Mseq (ψ n)) : ℂ)) *
        ∑ b ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ Y), e ((b : ℝ) / (Mseq (ψ n) : ℝ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ))) +
          (2 * Real.pi * Complex.I * (ξ : ℂ)) *
            ∫ y in (0 : ℝ)..(1 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * (empiricalCDF Y (Mseq (ψ n)) y : ℂ) := fun n => by
      have hM1 : 1 ≤ Mseq (ψ n) := by have := hM_ge (ψ n); omega
      have hs := (empiricalCDF_fourier_sum (N := Mseq (ψ n)) h0Y hM1 ξ).symm
      rw [← hs]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [e]
      rw [Complex.ofReal_div]
    simp_rw [hrew]
    simp only [Complex.ofReal_one, one_mul, mul_one]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hmeas : Measurable (empiricalCDF Y (Mseq (ψ n))) := (empiricalCDF_mono h0Y).measurable
      exact ((by fun_prop : Continuous _).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
    · intro n; refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrew' : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)) =
          ((-(2 * Real.pi * ξ * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew', Complex.norm_exp_ofReal_mul_I, one_mul,
          abs_of_nonneg (empiricalCDF_bounds h0Y y).1]
      exact (empiricalCDF_bounds h0Y y).2
    · have hae_cont : ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ContinuousAt G y := by
        rw [ae_iff]
        have hnull : volume {y : ℝ | ¬ ContinuousAt G y} = 0 :=
          G.mono.countable_not_continuousAt.measure_zero volume
        exact le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq hnull)) zero_le
      filter_upwards [hae_cont] with y hy
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hG_conv y hy))
  have hdisc_lim : Tendsto (fun n =>
      ((1 / (count X (Mseq (ψ n)) : ℂ)) *
        ∑ a ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ X), e ((a : ℝ) / (Mseq (ψ n) : ℝ))) *
      ((1 / (count Y (Mseq (ψ n)) : ℂ)) *
        ∑ b ∈ (Finset.range (Mseq (ψ n) + 1)).filter (· ∈ Y), e ((b : ℝ) / (Mseq (ψ n) : ℝ))))
      atTop (nhds (∫ t in (0 : ℝ)..(1 : ℝ), e t)) := by
    rw [Metric.tendsto_atTop]
    intro γ hγ
    let E_sum : ℕ := ∑ k ∈ Finset.range n₀, Int.natAbs ((rep X Y k : ℤ) - 1)
    let C_err : ℝ := (E_sum + C_const + Int.natAbs L + 4 : ℕ) + 2 * Real.pi * |ξ|
    obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hMψ_top) (max (2 * Int.natAbs L + 10) (Nat.ceil (4 * (C_err + 1) / γ) + 2))
    refine ⟨N₀, fun n hn => ?_⟩
    set M := Mseq (ψ n)
    have hMbig := hN₀ n hn
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < M)
    have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
      dsimp [e]; have hrew : -(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) =
          ((-(2 * Real.pi * ξ * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    have he_lip : ∀ s t : ℝ, ‖e s - e t‖ ≤ 2 * Real.pi * |ξ| * |s - t| := by
      intro s t
      have hderiv : ∀ u ∈ Set.uIcc t s,
          HasDerivAt e (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * e u) u := fun u _ => by
        dsimp [e]
        have hlin : HasDerivAt (fun x : ℝ => -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
            (-(2 * Real.pi * Complex.I * (ξ : ℂ))) u := by
          simpa [neg_mul] using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(2 * Real.pi * Complex.I * (ξ : ℂ)))
        simpa [mul_comm] using hlin.cexp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [← hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => -(2 * Real.pi * Complex.I * (ξ : ℂ)) * e u) (a := t) (b := s)
        (C := 2 * Real.pi * |ξ|) (fun u _ => by
          rw [norm_mul, he_norm, mul_one, norm_neg, norm_mul, norm_mul, norm_mul,
              Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos),
              Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
          exact le_rfl)
      simpa [Real.dist_eq, abs_sub_comm] using hbd
    set SX := (Finset.range (M + 1)).filter (· ∈ X)
    set SY := (Finset.range (M + 1)).filter (· ∈ Y)
    have hdouble : (∑ a ∈ SX, e ((a : ℝ) / (M : ℝ))) * (∑ b ∈ SY, e ((b : ℝ) / (M : ℝ))) =
        (∑ k ∈ Finset.range (M + 1), (rep X Y k : ℂ) * e ((k : ℝ) / (M : ℝ))) +
        ∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have he_add : ∀ p : ℕ × ℕ, e ((p.1 : ℝ) / (M : ℝ)) * e ((p.2 : ℝ) / (M : ℝ)) =
          e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ)) := fun p => by
        dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
      simp_rw [he_add]
      rw [← Finset.sum_filter_add_sum_filter_not (SX ×ˢ SY) (fun p => p.1 + p.2 ≤ M)]
      congr 1
      · rw [← Finset.sum_fiberwise_of_maps_to
          (s := (SX ×ˢ SY).filter (fun p => p.1 + p.2 ≤ M))
          (t := Finset.range (M + 1))
          (g := fun p : ℕ × ℕ => p.1 + p.2)
          (fun p hp => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hconst : ∀ p ∈ ((SX ×ˢ SY).filter (fun p => p.1 + p.2 ≤ M)).filter (fun p => p.1 + p.2 = k),
            e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ)) = e ((k : ℝ) / (M : ℝ)) := fun p hp => by
          rw [(Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1; norm_cast; rw [rep_eq_card_pairs]
        congr 1; ext ⟨a, b⟩
        simp only [SX, SY, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, _⟩, hab⟩; exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
        · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩; exact ⟨⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, by omega⟩, hab⟩
      · congr 1; ext p; simp only [Finset.mem_filter, not_le]
    have hdiff_sum : ‖((∑ a ∈ SX, e ((a : ℝ) / (M : ℝ))) * (∑ b ∈ SY, e ((b : ℝ) / (M : ℝ)))) -
        ∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ))‖ ≤ (E_sum + C_const + 1 : ℕ) := by
      rw [hdouble]
      have hsplit_r : ∑ k ∈ Finset.range (M + 1), (rep X Y k : ℂ) * e ((k : ℝ) / (M : ℝ)) -
          ∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ)) =
          (∑ k ∈ Finset.range n₀, (((rep X Y k : ℤ) - 1 : ℤ) : ℂ) * e ((k : ℝ) / (M : ℝ))) +
          e ((M : ℝ) / (M : ℝ)) := by
        rw [Finset.sum_range_succ, hrXY M (by have := hM_ge (ψ n); omega), Nat.cast_one, one_mul,
            add_sub_right_comm, ← Finset.sum_sub_distrib,
            ← Finset.sum_range_add_sum_Ico _ (by have := hM_ge (ψ n); omega : n₀ ≤ M)]
        have htail : ∑ k ∈ Finset.Ico n₀ M, ((rep X Y k : ℂ) * e ((k : ℝ) / (M : ℝ)) - e ((k : ℝ) / (M : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [hrXY k (Finset.mem_Ico.mp hk).1]; simp
        rw [htail, add_zero]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
      have hrew : ((∑ k ∈ Finset.range (M + 1), (rep X Y k : ℂ) * e ((k : ℝ) / (M : ℝ))) +
          ∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ))) -
          ∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ)) =
          (∑ k ∈ Finset.range n₀, (((rep X Y k : ℤ) - 1 : ℤ) : ℂ) * e ((k : ℝ) / (M : ℝ))) +
          e ((M : ℝ) / (M : ℝ)) +
          ∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ)) := by
        linear_combination hsplit_r
      rw [hrew]
      have hb1 : ‖∑ k ∈ Finset.range n₀, (((rep X Y k : ℤ) - 1 : ℤ) : ℂ) * e ((k : ℝ) / (M : ℝ))‖ ≤ (E_sum : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.range n₀, ‖(((rep X Y k : ℤ) - 1 : ℤ) : ℂ) * e ((k : ℝ) / (M : ℝ))‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.range n₀, (Int.natAbs ((rep X Y k : ℤ) - 1) : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, he_norm, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
                  ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ = (E_sum : ℝ) := by dsimp [E_sum]; push_cast; rfl
      have hb2 : ‖∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ))‖ ≤ (C_const : ℝ) := by
        calc _ ≤ ∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), ‖e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ))‖ := norm_sum_le _ _
          _ = (((SX ×ˢ SY).filter (fun p => M < p.1 + p.2)).card : ℝ) := by simp [he_norm]
          _ = (crossing X Y M : ℝ) := rfl
          _ ≤ (C_const : ℝ) := by exact_mod_cast hM_cross (ψ n)
      calc _ ≤ ‖∑ k ∈ Finset.range n₀, (((rep X Y k : ℤ) - 1 : ℤ) : ℂ) * e ((k : ℝ) / (M : ℝ))‖ +
              ‖e ((M : ℝ) / (M : ℝ))‖ +
              ‖∑ p ∈ (SX ×ˢ SY).filter (fun p => M < p.1 + p.2), e (((p.1 + p.2 : ℕ) : ℝ) / (M : ℝ))‖ := by
            exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (E_sum : ℝ) + 1 + (C_const : ℝ) := by rw [he_norm]; linarith
        _ = ((E_sum + C_const + 1 : ℕ) : ℝ) := by push_cast; ring
    have hriem : ‖(1 / (M : ℂ)) * (∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ))) -
        ∫ t in (0 : ℝ)..(1 : ℝ), e t‖ ≤ 2 * Real.pi * |ξ| / (M : ℝ) := by
      have hpart_int : ∫ t in (0 : ℝ)..(1 : ℝ), e t =
          ∑ k ∈ Finset.range M, ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e t := by
        have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / (M : ℝ))
          (n := M) (fun k _ => (by fun_prop : Continuous e).intervalIntegrable _ _)
        simp [div_self (ne_of_gt hMpos)] at h
        exact h.symm
      have hsum_rew : (1 / (M : ℂ)) * (∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ))) =
          ∑ k ∈ Finset.range M, ∫ _t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e ((k : ℝ) / (M : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const]
        have hlen : ((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by push_cast; ring
        rw [hlen, Complex.real_smul]; push_cast; ring
      rw [hpart_int, hsum_rew, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range M, ((∫ _t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e ((k : ℝ) / (M : ℝ))) -
              ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e t)‖
          ≤ ∑ k ∈ Finset.range M, ‖(∫ _t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e ((k : ℝ) / (M : ℝ))) -
              ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), e t‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range M, (2 * Real.pi * |ξ| / (M : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous e).intervalIntegrable _ _)]
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun t : ℝ => e ((k : ℝ) / (M : ℝ)) - e t)
              (a := (k : ℝ) / (M : ℝ)) (b := ((k + 1 : ℕ) : ℝ) / (M : ℝ))
              (C := 2 * Real.pi * |ξ| / (M : ℝ))
              (fun t ht => by
                rw [Set.uIoc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hMpos))] at ht
                have hdist : |(k : ℝ) / (M : ℝ) - t| ≤ 1 / (M : ℝ) := by
                  rw [abs_le]; constructor <;> push_cast at ht <;> linarith [ht.1, ht.2, show ((k : ℝ) + 1) / (M : ℝ) = (k : ℝ) / (M : ℝ) + 1 / (M : ℝ) by ring]
                calc ‖e ((k : ℝ) / (M : ℝ)) - e t‖ ≤ 2 * Real.pi * |ξ| * |(k : ℝ) / (M : ℝ) - t| := he_lip _ _
                  _ ≤ 2 * Real.pi * |ξ| * (1 / (M : ℝ)) := by gcongr
                  _ = 2 * Real.pi * |ξ| / (M : ℝ) := by ring)
            have hlen : |((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)| = 1 / (M : ℝ) := by
              rw [show ((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) by push_cast; ring,
                  abs_of_pos (by positivity)]
            rw [hlen] at hbd
            calc _ ≤ 2 * Real.pi * |ξ| / (M : ℝ) * (1 / (M : ℝ)) := hbd
              _ = 2 * Real.pi * |ξ| / (M : ℝ) ^ 2 := by ring
        _ = (M : ℝ) * (2 * Real.pi * |ξ| / (M : ℝ) ^ 2) := by simp
        _ = 2 * Real.pi * |ξ| / (M : ℝ) := by field_simp [ne_of_gt hMpos]
    have hML : ((count X M : ℂ) * (count Y M : ℂ)) = (M : ℂ) + (L : ℂ) := by
      have h1 : ((count X M : ℂ) * (count Y M : ℂ)) - (M : ℂ) = (L : ℂ) := by exact_mod_cast hM_L (ψ n)
      linear_combination h1
    have hML_pos : (M : ℝ) / 2 ≤ (M : ℝ) + (L : ℝ) := by
      have hL_ge : -(Int.natAbs L : ℝ) ≤ (L : ℝ) := by
        have h1 : -|(L : ℝ)| ≤ (L : ℝ) := neg_abs_le (L : ℝ)
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
      have : (2 * Int.natAbs L + 10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hMbig
      linarith
    have hML_ne : ((M : ℂ) + (L : ℂ)) ≠ 0 := by
      have hpos : (0 : ℝ) < (M : ℝ) + (L : ℝ) := by linarith
      have hcast : ((M : ℂ) + (L : ℂ)) = (((M : ℝ) + (L : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    set S_prod := (∑ a ∈ SX, e ((a : ℝ) / (M : ℝ))) * (∑ b ∈ SY, e ((b : ℝ) / (M : ℝ)))
    set S_M := ∑ k ∈ Finset.range M, e ((k : ℝ) / (M : ℝ))
    have hS_M_norm : ‖S_M‖ ≤ (M : ℝ) := by
      calc ‖S_M‖ ≤ ∑ k ∈ Finset.range M, ‖e ((k : ℝ) / (M : ℝ))‖ := norm_sum_le _ _
        _ = (M : ℝ) := by simp [he_norm]
    have hlhs_rew : ((1 / (count X M : ℂ)) * ∑ a ∈ SX, e ((a : ℝ) / (M : ℝ))) *
        ((1 / (count Y M : ℂ)) * ∑ b ∈ SY, e ((b : ℝ) / (M : ℝ))) =
        (1 / ((M : ℂ) + (L : ℂ))) * S_prod := by
      dsimp only [S_prod]; rw [← hML]; ring
    rw [dist_eq_norm, hlhs_rew]
    have hsplit3 : (1 / ((M : ℂ) + (L : ℂ))) * S_prod - ∫ t in (0 : ℝ)..(1 : ℝ), e t =
        (1 / ((M : ℂ) + (L : ℂ))) * (S_prod - S_M) +
        ((1 / ((M : ℂ) + (L : ℂ)) - 1 / (M : ℂ)) * S_M) +
        ((1 / (M : ℂ)) * S_M - ∫ t in (0 : ℝ)..(1 : ℝ), e t) := by ring
    rw [hsplit3]
    have hnorm_ML : ‖(M : ℂ) + (L : ℂ)‖ = (M : ℝ) + (L : ℝ) := by
      have hcast : (M : ℂ) + (L : ℂ) = (((M : ℝ) + (L : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have ht1 : ‖(1 / ((M : ℂ) + (L : ℂ))) * (S_prod - S_M)‖ ≤ 2 * ((E_sum + C_const + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [norm_mul, norm_div, norm_one, hnorm_ML, one_div, inv_mul_eq_div]
      calc ‖S_prod - S_M‖ / ((M : ℝ) + (L : ℝ))
          ≤ ((E_sum + C_const + 1 : ℕ) : ℝ) / ((M : ℝ) + (L : ℝ)) :=
            div_le_div_of_nonneg_right hdiff_sum (by linarith)
        _ ≤ ((E_sum + C_const + 1 : ℕ) : ℝ) / ((M : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hML_pos
        _ = 2 * ((E_sum + C_const + 1 : ℕ) : ℝ) / (M : ℝ) := by ring
    have ht2 : ‖(1 / ((M : ℂ) + (L : ℂ)) - 1 / (M : ℂ)) * S_M‖ ≤ 2 * (Int.natAbs L : ℝ) / (M : ℝ) := by
      have hsub : 1 / ((M : ℂ) + (L : ℂ)) - 1 / (M : ℂ) = -(L : ℂ) / (((M : ℂ) + (L : ℂ)) * (M : ℂ)) := by
        have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM_ge (ψ n); omega)
        field_simp [hML_ne, hMne]; ring
      have hnorm_L : ‖(L : ℂ)‖ = (Int.natAbs L : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hnorm_M : ‖(M : ℂ)‖ = (M : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [hsub, norm_mul, norm_div, norm_neg, norm_mul, hnorm_ML, hnorm_M, hnorm_L]
      have h1 : ((Int.natAbs L : ℝ) / (((M : ℝ) + (L : ℝ)) * (M : ℝ))) * ‖S_M‖ ≤
          ((Int.natAbs L : ℝ) / (((M : ℝ) + (L : ℝ)) * (M : ℝ))) * (M : ℝ) := by gcongr
      have h2 : ((Int.natAbs L : ℝ) / (((M : ℝ) + (L : ℝ)) * (M : ℝ))) * (M : ℝ) =
          (Int.natAbs L : ℝ) / ((M : ℝ) + (L : ℝ)) := by field_simp [ne_of_gt hMpos]
      have h3 : (Int.natAbs L : ℝ) / ((M : ℝ) + (L : ℝ)) ≤ (Int.natAbs L : ℝ) / ((M : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hML_pos
      have h4 : (Int.natAbs L : ℝ) / ((M : ℝ) / 2) = 2 * (Int.natAbs L : ℝ) / (M : ℝ) := by ring
      linarith
    have htot : ‖(1 / ((M : ℂ) + (L : ℂ))) * (S_prod - S_M) +
        (1 / ((M : ℂ) + (L : ℂ)) - 1 / (M : ℂ)) * S_M +
        ((1 / (M : ℂ)) * S_M - ∫ t in (0 : ℝ)..(1 : ℝ), e t)‖ ≤ 2 * C_err / (M : ℝ) := by
      calc _ ≤ ‖(1 / ((M : ℂ) + (L : ℂ))) * (S_prod - S_M)‖ +
              ‖(1 / ((M : ℂ) + (L : ℂ)) - 1 / (M : ℂ)) * S_M‖ +
              ‖(1 / (M : ℂ)) * S_M - ∫ t in (0 : ℝ)..(1 : ℝ), e t‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 2 * ((E_sum + C_const + 1 : ℕ) : ℝ) / (M : ℝ) +
            2 * (Int.natAbs L : ℝ) / (M : ℝ) + 2 * Real.pi * |ξ| / (M : ℝ) := by linarith
        _ ≤ 2 * C_err / (M : ℝ) := by
            rw [← add_div, ← add_div]
            apply div_le_div_of_nonneg_right _ (le_of_lt hMpos)
            dsimp [C_err]; push_cast; linarith [show 0 ≤ 2 * Real.pi * |ξ| by positivity]
    have hlt_γ : 2 * C_err / (M : ℝ) < γ := by
      rw [div_lt_iff₀ hMpos]
      have h1' : Nat.ceil (4 * (C_err + 1) / γ) + 2 ≤ M := le_trans (le_max_right _ _) hMbig
      have h2' : 4 * (C_err + 1) / γ < (M : ℝ) := by
        have h3' : ((Nat.ceil (4 * (C_err + 1) / γ) + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1'
        push_cast at h3'; linarith [Nat.le_ceil (4 * (C_err + 1) / γ)]
      have h3' := (div_lt_iff₀ hγ).mp h2'
      nlinarith [show 0 ≤ C_err by dsimp [C_err]; positivity]
    linarith
  exact tendsto_nhds_unique (hF_lim.mul hG_lim) hdisc_lim

set_option maxHeartbeats 1200000 in
/-- Part 6b: Unified contradiction lemma for a strictly increasing sequence `Mseq` of
Type Y-small bad levels (`maxBelow Y M ∈ (1/4 + δ₀, 3/8 - δ₀) * M`). -/
private lemma exact_endpoint_contra {X Y : Set ℕ} {L : ℤ} {n₀ N_κ C_const : ℕ} {κ δ₀ ε : ℝ}
    (hXY : IsAlmostPerfect X Y) (h0X : 0 ∈ X) (h0Y : 0 ∈ Y)
    (hrXY : ∀ n ≥ n₀, rep X Y n = 1)
    (hκ_gt1 : 1 < κ) (hκ_lt : κ < 8 / 5)
    (hκXY : ∀ n ≥ N_κ, ((count X n * count Y n : ℕ) : ℝ) ≤ κ * n)
    (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    (Mseq : ℕ → ℕ) (hM_mono : StrictMono Mseq)
    (hM_ge : ∀ j, max n₀ (max N_κ 10) ≤ Mseq j)
    (hM_L : ∀ j, (count X (Mseq j) * count Y (Mseq j) : ℤ) - Mseq j = L)
    (hM_cross : ∀ j, crossing X Y (Mseq j) ≤ C_const)
    (hM_b : ∀ j, (1 / 4 + δ₀) * (Mseq j : ℝ) < (maxBelow Y (Mseq j) : ℝ) ∧
          (maxBelow Y (Mseq j) : ℝ) < (3 / 8 - δ₀) * (Mseq j : ℝ))
    (hM_bad : ∀ j, ¬ (|(maxBelow X (Mseq j) : ℝ) - (2 / 3 : ℝ) * (Mseq j : ℝ)| < ε * (Mseq j : ℝ) ∧
             |(maxBelow Y (Mseq j) : ℝ) - (1 / 3 : ℝ) * (Mseq j : ℝ)| < ε * (Mseq j : ℝ))) :
    False := by
  let Fj : ℕ → ℝ → ℝ := fun j => empiricalCDF X (Mseq j)
  let Gj : ℕ → ℝ → ℝ := fun j => empiricalCDF Y (Mseq j)
  let αj : ℕ → ℝ := fun j => (maxBelow Y (Mseq j) : ℝ) / (Mseq j : ℝ)
  have hα_b : ∀ j, 0 ≤ αj j ∧ αj j ≤ 1 := fun j => by
    dsimp [αj]; have hMpos : (0 : ℝ) < (Mseq j : ℝ) := by exact_mod_cast (by have := hM_ge j; omega : 0 < Mseq j)
    exact ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast maxBelow_le Y (Mseq j))⟩
  obtain ⟨ψ, F, G, α, hψ_mono, _, _, hα_lim, hFb, hF0, hF1', hGb, hG0, hG1', hF_conv, hG_conv⟩ :=
    helly_diagonal_extraction Fj Gj αj
      (fun j => empiricalCDF_mono h0X) (fun j => empiricalCDF_mono h0Y)
      (fun j x hx => by unfold Fj empiricalCDF; exact if_pos hx)
      (fun j x hx => by unfold Fj empiricalCDF; rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith)), if_pos hx])
      (fun j x hx => by unfold Gj empiricalCDF; exact if_pos hx)
      (fun j x hx => by unfold Gj empiricalCDF; rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith)), if_pos hx])
      (fun j => empiricalCDF_bounds h0X) (fun j => empiricalCDF_bounds h0Y) hα_b
  have hMψ_top : Tendsto (fun n => Mseq (ψ n)) atTop atTop :=
    (hM_mono.comp hψ_mono).tendsto_atTop
  have hα_bounds : 1 / 4 + δ₀ ≤ α ∧ α ≤ 3 / 8 - δ₀ := by
    constructor
    · refine ge_of_tendsto hα_lim (Eventually.of_forall fun n => ?_)
      dsimp [αj]; rw [le_div_iff₀ (by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < Mseq (ψ n)))]
      exact le_of_lt (hM_b (ψ n)).1
    · refine le_of_tendsto hα_lim (Eventually.of_forall fun n => ?_)
      dsimp [αj]; rw [div_le_iff₀ (by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < Mseq (ψ n)))]
      exact le_of_lt (hM_b (ψ n)).2
  have hα_lo : 1 / 4 < α := by linarith
  have hα_hi : α < 3 / 8 := by linarith
  have hX_lim : Tendsto (fun n => (maxBelow X (Mseq (ψ n)) : ℝ) / (Mseq (ψ n) : ℝ)) atTop (nhds (1 - α)) := by
    have hsum_err : Tendsto (fun n => ((maxBelow X (Mseq (ψ n)) + maxBelow Y (Mseq (ψ n)) : ℕ) : ℝ) / (Mseq (ψ n) : ℝ)) atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨K, hK⟩ := exists_nat_gt (max (4 * ((C_const + 1 : ℕ) : ℝ) / δ) (4 * ((Int.natAbs L + n₀ + 1 : ℕ) : ℝ) / δ))
      obtain ⟨NX, hNX⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop hXY.A_inf)) K
      obtain ⟨NY, hNY⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop hXY.B_inf)) K
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hMψ_top) (max (max NX NY) (max K (4 * (Int.natAbs L + n₀ + 1))))
      refine ⟨N₀, fun n hn => ?_⟩
      set M := Mseq (ψ n)
      have hM_big := hN₀ n hn
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < M)
      obtain ⟨hsum_lo, hsum_hi⟩ := sum_maxBelow_bounds h0X h0Y hrXY (by have := hM_ge (ψ n); omega) (hM_cross (ψ n))
      have hX_big : (K : ℝ) ≤ (count X M : ℝ) := by exact_mod_cast hNX M (by omega)
      have hY_big : (K : ℝ) ≤ (count Y M : ℝ) := by exact_mod_cast hNY M (by omega)
      have hXY_eq : (count X M : ℝ) * (count Y M : ℝ) = (M : ℝ) + (L : ℝ) := by
        have := hM_L (ψ n)
        have h1 : ((count X M * count Y M : ℕ) : ℝ) - (M : ℝ) = (L : ℝ) := by exact_mod_cast this
        push_cast at h1; linarith
      have hL_le : (L : ℝ) ≤ (Int.natAbs L : ℝ) := by
        have h1 : (L : ℝ) ≤ |(L : ℝ)| := le_abs_self (L : ℝ)
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
      have hK1 : 4 * ((C_const + 1 : ℕ) : ℝ) < δ * (K : ℝ) := by
        linarith [(div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_left _ _) hK)]
      have hK2 : 4 * ((Int.natAbs L + n₀ + 1 : ℕ) : ℝ) < δ * (K : ℝ) := by
        linarith [(div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hK)]
      have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show K ≤ M by omega)
      have h1 : (M : ℝ) ≤ ((maxBelow X M + maxBelow Y M : ℕ) : ℝ) := by exact_mod_cast hsum_lo
      have h2 : ((maxBelow X M + maxBelow Y M : ℕ) : ℝ) ≤ (M : ℝ) + (C_const : ℝ) * ((count X M : ℝ) + (count Y M : ℝ)) + (n₀ : ℝ) := by
        have : ((maxBelow X M + maxBelow Y M : ℕ) : ℝ) ≤ ((M + C_const * (count X M + count Y M) + n₀ : ℕ) : ℝ) := by
          exact_mod_cast hsum_hi
        push_cast at this ⊢; linarith
      have hC_le : (C_const : ℝ) ≤ ((C_const + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hCX : (C_const : ℝ) * (count X M : ℝ) ≤ (δ / 3) * (M : ℝ) := by
        have : (K : ℝ) * (count X M : ℝ) ≤ (M : ℝ) + (Int.natAbs L : ℝ) := by nlinarith
        have : (Int.natAbs L : ℝ) ≤ (M : ℝ) / 4 := by
          have : 4 * Int.natAbs L ≤ M := by omega
          have : 4 * (Int.natAbs L : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      have hCY : (C_const : ℝ) * (count Y M : ℝ) ≤ (δ / 3) * (M : ℝ) := by
        have : (K : ℝ) * (count Y M : ℝ) ≤ (M : ℝ) + (Int.natAbs L : ℝ) := by nlinarith
        have : (Int.natAbs L : ℝ) ≤ (M : ℝ) / 4 := by
          have : 4 * Int.natAbs L ≤ M := by omega
          have : 4 * (Int.natAbs L : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      have hn0_sm : (n₀ : ℝ) < (δ / 3) * (M : ℝ) := by
        have : (n₀ : ℝ) ≤ ((Int.natAbs L + n₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      rw [Real.dist_eq, abs_of_nonneg (by rw [sub_nonneg, one_le_div hMpos]; exact h1)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
      nlinarith
    have hsub := hsum_err.sub hα_lim
    refine hsub.congr fun n => ?_
    dsimp [αj]; push_cast; ring
  have hG_at_α : ∀ x ≥ α, G x = 1 := by
    intro x hx
    apply le_antisymm (hGb x).2
    have hgt : ∀ y > α, G y = 1 := by
      intro y hy
      have hex_z : ∃ z ∈ Set.Ioo α y, ContinuousAt G z := by
        by_contra hall; push Not at hall
        have hsub : Set.Ioo α y ⊆ {z | ¬ ContinuousAt G z} := fun z hz => hall z hz
        exact absurd (G.mono.countable_not_continuousAt.mono hsub) (not_countable_Ioo hy)
      obtain ⟨z, hz, hz_cont⟩ := hex_z
      have hlim_z := hG_conv z hz_cont
      have hev1 : ∀ᶠ n in atTop, Gj (ψ n) z = 1 := by
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hα_lim) ((z - α) / 2) (by linarith [hz.1])
        rw [Filter.eventually_atTop]
        refine ⟨N₁, fun n hn => ?_⟩
        have hclose := hN₁ n hn
        rw [Real.dist_eq, abs_lt] at hclose
        have hMpos : (0 : ℝ) < (Mseq (ψ n) : ℝ) := by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < Mseq (ψ n))
        have hmax_lt : (maxBelow Y (Mseq (ψ n)) : ℝ) < z * (Mseq (ψ n) : ℝ) := by
          have : αj (ψ n) < z := by linarith
          dsimp [αj] at this; exact (div_lt_iff₀ hMpos).mp this
        unfold Gj empiricalCDF
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith [hz.1]))]
        split_ifs with hz1
        · rfl
        · have hle_fl : maxBelow Y (Mseq (ψ n)) ≤ ⌊z * (Mseq (ψ n) : ℝ)⌋₊ :=
            Nat.le_floor (le_of_lt hmax_lt)
          have hcnt_eq : count Y ⌊z * (Mseq (ψ n) : ℝ)⌋₊ = count Y (Mseq (ψ n)) := by
            apply le_antisymm
            · exact count_mono Y (Nat.floor_le_of_le (by nlinarith))
            · rw [← count_maxBelow_eq h0Y]; exact count_mono Y hle_fl
          rw [hcnt_eq, div_self (by exact_mod_cast (count_pos_of_mem h0Y (Nat.zero_le _)).ne')]
      have hGz1 : G z = 1 := tendsto_nhds_unique hlim_z (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
      exact le_antisymm (hGb y).2 (hGz1 ▸ G.mono (le_of_lt hz.2))
    have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (nhdsWithin x (Set.Ici x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [one_div] using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun n => show x ≤ x + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hl : Tendsto (fun n : ℕ => G (x + 1 / ((n : ℝ) + 1))) atTop (nhds (G x)) :=
      (G.right_continuous x).tendsto.comp hseq
    have h1_n : ∀ n : ℕ, G (x + 1 / ((n : ℝ) + 1)) = 1 := fun n =>
      hgt _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact le_of_eq (tendsto_nhds_unique (hl.congr h1_n) tendsto_const_nhds).symm
  have hF_at_1α : ∀ x ≥ 1 - α, F x = 1 := by
    intro x hx
    apply le_antisymm (hFb x).2
    have hgt : ∀ y > 1 - α, F y = 1 := by
      intro y hy
      have hex_z : ∃ z ∈ Set.Ioo (1 - α) y, ContinuousAt F z := by
        by_contra hall; push Not at hall
        have hsub : Set.Ioo (1 - α) y ⊆ {z | ¬ ContinuousAt F z} := fun z hz => hall z hz
        exact absurd (F.mono.countable_not_continuousAt.mono hsub) (not_countable_Ioo hy)
      obtain ⟨z, hz, hz_cont⟩ := hex_z
      have hlim_z := hF_conv z hz_cont
      have hev1 : ∀ᶠ n in atTop, Fj (ψ n) z = 1 := by
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hX_lim) ((z - (1 - α)) / 2) (by linarith [hz.1])
        rw [Filter.eventually_atTop]
        refine ⟨N₁, fun n hn => ?_⟩
        have hclose := hN₁ n hn
        rw [Real.dist_eq, abs_lt] at hclose
        have hMpos : (0 : ℝ) < (Mseq (ψ n) : ℝ) := by exact_mod_cast (by have := hM_ge (ψ n); omega : 0 < Mseq (ψ n))
        have hmax_lt : (maxBelow X (Mseq (ψ n)) : ℝ) < z * (Mseq (ψ n) : ℝ) :=
          (div_lt_iff₀ hMpos).mp (by linarith)
        unfold Fj empiricalCDF
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith [hz.1]))]
        split_ifs with hz1
        · rfl
        · have hle_fl : maxBelow X (Mseq (ψ n)) ≤ ⌊z * (Mseq (ψ n) : ℝ)⌋₊ :=
            Nat.le_floor (le_of_lt hmax_lt)
          have hcnt_eq : count X ⌊z * (Mseq (ψ n) : ℝ)⌋₊ = count X (Mseq (ψ n)) := by
            apply le_antisymm
            · exact count_mono X (Nat.floor_le_of_le (by nlinarith))
            · rw [← count_maxBelow_eq h0X]; exact count_mono X hle_fl
          rw [hcnt_eq, div_self (by exact_mod_cast (count_pos_of_mem h0X (Nat.zero_le _)).ne')]
      have hFz1 : F z = 1 := tendsto_nhds_unique hlim_z (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
      exact le_antisymm (hFb y).2 (hFz1 ▸ F.mono (le_of_lt hz.2))
    have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (nhdsWithin x (Set.Ici x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [one_div] using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun n => show x ≤ x + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hl : Tendsto (fun n : ℕ => F (x + 1 / ((n : ℝ) + 1))) atTop (nhds (F x)) :=
      (F.right_continuous x).tendsto.comp hseq
    have h1_n : ∀ n : ℕ, F (x + 1 / ((n : ℝ) + 1)) = 1 := fun n =>
      hgt _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact le_of_eq (tendsto_nhds_unique (hl.congr h1_n) tendsto_const_nhds).symm
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t * G t ≤ κ * t := by
    intro t ht
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hlt : t < min 1 (t + δ / κ) := lt_min ht.2 (by have : 0 < δ / κ := div_pos hδ (by linarith); linarith)
    have hex_u : ∃ u ∈ Set.Ioo t (min 1 (t + δ / κ)), ContinuousAt F u ∧ ContinuousAt G u := by
      by_contra hall; push Not at hall
      have hsub : Set.Ioo t (min 1 (t + δ / κ)) ⊆ {y | ¬ ContinuousAt F y} ∪ {y | ¬ ContinuousAt G y} := by
        intro y hy; by_cases h1' : ContinuousAt F y; exact Or.inr (hall y hy h1'); exact Or.inl h1'
      exact absurd ((F.mono.countable_not_continuousAt.union G.mono.countable_not_continuousAt).mono hsub)
        (not_countable_Ioo hlt)
    obtain ⟨u, hu, huF, huG⟩ := hex_u
    have hprod_lim : Tendsto (fun n => Fj (ψ n) u * Gj (ψ n) u) atTop (nhds (F u * G u)) :=
      (hF_conv u huF).mul (hG_conv u huG)
    have hu_pos : 0 < u := lt_trans ht.1 hu.1
    have hu_lt1 : u < 1 := lt_of_lt_of_le hu.2 (min_le_left _ _)
    have hκu : F u * G u ≤ κ * u := by
      have hlim_rhs : Tendsto (fun n => κ * u * (Mseq (ψ n) : ℝ) / ((Mseq (ψ n) : ℝ) + (L : ℝ))) atTop (nhds (κ * u)) := by
        have h1 : Tendsto (fun n => (Mseq (ψ n) : ℝ) / ((Mseq (ψ n) : ℝ) + (L : ℝ))) atTop (nhds 1) := by
          rw [Metric.tendsto_atTop]; intro γ hγ
          obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hMψ_top) (max (2 * Int.natAbs L + 1) (Nat.ceil (2 * (Int.natAbs L : ℝ) / γ) + 1))
          refine ⟨N₀, fun n hn => ?_⟩
          set M := Mseq (ψ n)
          have hMbig := hN₀ n hn
          have hM_L_pos : 0 < (M : ℝ) + (L : ℝ) := by
            have hL_ge : -(Int.natAbs L : ℝ) ≤ (L : ℝ) := by
              have := neg_abs_le L; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
            have h1' : (2 * Int.natAbs L + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hMbig)
            linarith
          have hdiff : (M : ℝ) / ((M : ℝ) + (L : ℝ)) - 1 = -(L : ℝ) / ((M : ℝ) + (L : ℝ)) := by
            field_simp [ne_of_gt hM_L_pos]; ring
          rw [Real.dist_eq, hdiff, abs_div, abs_neg, abs_of_pos hM_L_pos, div_lt_iff₀ hM_L_pos]
          have hLabs : |(L : ℝ)| = (Int.natAbs L : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hLabs]
          have hM2 : (M : ℝ) / 2 ≤ (M : ℝ) + (L : ℝ) := by
            have hL_ge : -(Int.natAbs L : ℝ) ≤ (L : ℝ) := by
              have := neg_abs_le L; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
            have h1' : (2 * Int.natAbs L + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hMbig)
            linarith
          have hM_γ : 2 * (Int.natAbs L : ℝ) / γ < (M : ℝ) := by
            have h1' : Nat.ceil (2 * (Int.natAbs L : ℝ) / γ) + 1 ≤ M := le_trans (le_max_right _ _) hMbig
            have h2' : 2 * (Int.natAbs L : ℝ) / γ ≤ (Nat.ceil (2 * (Int.natAbs L : ℝ) / γ) : ℝ) := Nat.le_ceil _
            have h3' : ((Nat.ceil (2 * (Int.natAbs L : ℝ) / γ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1'
            push_cast at h3'; linarith
          have h1' : 2 * (Int.natAbs L : ℝ) < γ * (M : ℝ) := by linarith [(div_lt_iff₀ hγ).mp hM_γ]
          nlinarith
        simpa [mul_div_assoc] using (tendsto_const_nhds (x := κ * u)).mul h1
      refine le_of_tendsto_of_tendsto hprod_lim hlim_rhs ?_
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hMψ_top) (max (Nat.ceil (((N_κ : ℝ) + 1) / u) + 1) (2 * Int.natAbs L + 1))
      rw [Filter.EventuallyLE, Filter.eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      set M := Mseq (ψ n)
      have hMbig := hN₀ n hn
      have hfl_ge : N_κ ≤ ⌊u * (M : ℝ)⌋₊ := by
        have h1' : (((N_κ : ℝ) + 1) / u) < (M : ℝ) := by
          have h2' : Nat.ceil (((N_κ : ℝ) + 1) / u) + 1 ≤ M := le_trans (le_max_left _ _) hMbig
          have h3' : ((Nat.ceil (((N_κ : ℝ) + 1) / u) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2'
          push_cast at h3'; linarith [Nat.le_ceil (((N_κ : ℝ) + 1) / u)]
        have h2' : (N_κ : ℝ) + 1 < u * (M : ℝ) := by
          have := (div_lt_iff₀ hu_pos).mp h1'; linarith
        exact Nat.le_floor (by linarith)
      have hκ_u := hκXY ⌊u * (M : ℝ)⌋₊ hfl_ge
      unfold Fj Gj empiricalCDF
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith)),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith)),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith)),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith))]
      have hXY_eq : (count X M : ℝ) * (count Y M : ℝ) = (M : ℝ) + (L : ℝ) := by
        have := hM_L (ψ n)
        have h1 : ((count X M * count Y M : ℕ) : ℝ) - (M : ℝ) = (L : ℝ) := by exact_mod_cast this
        push_cast at h1; linarith
      have hM_L_pos : 0 < (M : ℝ) + (L : ℝ) := by
        have hL_ge : -(Int.natAbs L : ℝ) ≤ (L : ℝ) := by
          have := neg_abs_le L; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
        have h1' : (2 * Int.natAbs L + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hMbig)
        linarith
      rw [div_mul_div_comm, hXY_eq, div_le_div_iff_of_pos_right hM_L_pos]
      have hfl_le : (⌊u * (M : ℝ)⌋₊ : ℝ) ≤ u * (M : ℝ) := Nat.floor_le (by positivity)
      have hκ_u' : (count X ⌊u * (M : ℝ)⌋₊ : ℝ) * (count Y ⌊u * (M : ℝ)⌋₊ : ℝ) ≤ κ * (⌊u * (M : ℝ)⌋₊ : ℝ) := by
        simpa [Nat.cast_mul] using hκ_u
      nlinarith
    have hmono_FG : F t * G t ≤ F u * G u :=
      mul_le_mul (F.mono (le_of_lt hu.1)) (G.mono (le_of_lt hu.1)) (hGb t).1 (hFb u).1
    have hu_le : u ≤ t + δ / κ := le_trans (le_of_lt hu.2) (min_le_right _ _)
    have hmul_u : κ * u ≤ κ * t + δ := by
      have h1 : κ * (t + δ / κ) = κ * t + δ := by field_simp [ne_of_gt (by linarith : 0 < κ)]
      nlinarith
    linarith
  have hconv : ∀ ξ : ℝ, fourierM F.measure ξ * fourierM G.measure ξ =
      ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))) :=
    empirical_fourier_conv_limit h0X h0Y hrXY Mseq ψ hM_ge hM_L hM_cross hMψ_top
      hF0 hF1' hG0 hG1' hF_conv hG_conv
  obtain ⟨hG_lt, hF_lt⟩ := convM_eq_vol_unit_strict (by linarith) (by linarith) hFb hF0 hF1' hGb hG0 hG1' hF_at_1α hG_at_α hconv
  have hα_third : α = 1 / 3 :=
    binary_endpoint_eq_one_third hκ_lt hα_lo hα_hi hF0 hF_at_1α hF_lt hG0 hG_at_α hG_lt hconv hbound
  rw [hα_third] at hα_lim hX_lim
  have h23 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [h23] at hX_lim
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hα_lim) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hX_lim) ε hε
  let n₀' := max N₁ N₂
  have h1 := hN₁ n₀' (le_max_left _ _)
  have h2 := hN₂ n₀' (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  have hMpos : (0 : ℝ) < (Mseq (ψ n₀') : ℝ) := by exact_mod_cast (by have := hM_ge (ψ n₀'); omega : 0 < Mseq (ψ n₀'))
  have hX_close : |(maxBelow X (Mseq (ψ n₀')) : ℝ) - (2 / 3 : ℝ) * (Mseq (ψ n₀') : ℝ)| < ε * (Mseq (ψ n₀') : ℝ) := by
    have hrew : (maxBelow X (Mseq (ψ n₀')) : ℝ) / (Mseq (ψ n₀') : ℝ) - 2 / 3 =
        ((maxBelow X (Mseq (ψ n₀')) : ℝ) - 2 / 3 * (Mseq (ψ n₀') : ℝ)) / (Mseq (ψ n₀') : ℝ) := by field_simp [ne_of_gt hMpos]
    rw [hrew, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos] at h2
    exact h2
  have hY_close : |(maxBelow Y (Mseq (ψ n₀')) : ℝ) - (1 / 3 : ℝ) * (Mseq (ψ n₀') : ℝ)| < ε * (Mseq (ψ n₀') : ℝ) := by
    dsimp [αj] at h1
    have hrew : (maxBelow Y (Mseq (ψ n₀')) : ℝ) / (Mseq (ψ n₀') : ℝ) - 1 / 3 =
        ((maxBelow Y (Mseq (ψ n₀')) : ℝ) - 1 / 3 * (Mseq (ψ n₀') : ℝ)) / (Mseq (ψ n₀') : ℝ) := by field_simp [ne_of_gt hMpos]
    rw [hrew, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos] at h1
    exact h1
  exact hM_bad (ψ n₀') ⟨hX_close, hY_close⟩

set_option maxHeartbeats 800000 in
/-- **Step 1 Main Theorem (`exact_endpoint_asymptotics`):**
Let `A, B ⊆ ℕ` be infinite almost perfect additive complements with `0 ∈ A ∩ B`,
`L = minExcess A B`, and `upperRatio A B < 8 / 5`. Then for every `ε > 0`, there exists
`N₁ : ℕ` such that for EVERY `N ≥ N₁` with `(count A N * count B N : ℤ) - N = L`, either:
* `|maxBelow A N / N - 2/3| < ε` and `|maxBelow B N / N - 1/3| < ε`, OR
* `|maxBelow B N / N - 2/3| < ε` and `|maxBelow A N / N - 1/3| < ε`. -/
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
  intro L ε hε
  obtain ⟨n₀, hn₀, hr⟩ := eventual_unique_rep h
  obtain ⟨L', ⟨N_lb, hN_lb⟩, _, hL'_eq⟩ := exists_minExcess_spec h
  have hLL' : L = L' := hL'_eq
  let C_const : ℕ := (L - 1 - ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1)).toNat
  obtain ⟨κ, hΛ_lt_κ, hκ_lt, N_κ, hκ⟩ := exists_kappa_of_upperRatio_lt h hΛ
  have hκ_gt1 : 1 < κ := by
    have h1_le : 1 ≤ upperRatio A B := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hsub : 1 - δ ≤ upperRatio A B := by
        apply upperRatio_ge_of_frequently h
        intro N
        let m := max (max N N_lb) (Nat.ceil ((Int.natAbs L' + 1 : ℝ) / δ) + 1)
        refine ⟨m, le_trans (le_max_left _ _) (le_max_left _ _), by omega, ?_⟩
        have hge := hN_lb m (le_trans (le_max_right _ _) (le_max_left _ _))
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [le_div_iff₀ hm_pos]
        have hge_r : (L' : ℝ) + (m : ℝ) ≤ ((count A m * count B m : ℕ) : ℝ) := by
          have : L' + (m : ℤ) ≤ (count A m * count B m : ℤ) := by omega
          exact_mod_cast this
        have hL_le : -(Int.natAbs L' : ℝ) ≤ (L' : ℝ) := by
          have := neg_abs_le L'; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
        have hm_big : (Int.natAbs L' + 1 : ℝ) / δ ≤ (m : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((Int.natAbs L' + 1 : ℝ) / δ) ≤ m by omega))
        have hδm : (Int.natAbs L' + 1 : ℝ) ≤ δ * (m : ℝ) := by
          linarith [(div_le_iff₀ hδ).mp hm_big]
        nlinarith
      linarith
    linarith
  by_contra hbad
  let badAt (N : ℕ) : Prop :=
    (count A N * count B N : ℤ) - (N : ℤ) = L ∧
    ¬ (|(maxBelow A N : ℝ) - (2 / 3 : ℝ) * (N : ℝ)| < ε * (N : ℝ) ∧
       |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * (N : ℝ)| < ε * (N : ℝ)) ∧
    ¬ (|(maxBelow B N : ℝ) - (2 / 3 : ℝ) * (N : ℝ)| < ε * (N : ℝ) ∧
       |(maxBelow A N : ℝ) - (1 / 3 : ℝ) * (N : ℝ)| < ε * (N : ℝ))
  have hbad' : ∀ N₁ : ℕ, ∃ N ≥ N₁, badAt N := by
    intro N₁
    by_contra hall
    apply hbad
    refine ⟨N₁, fun N hN hL => ?_⟩
    by_contra hneither
    exact hall ⟨N, hN, hL, fun h1 => hneither (Or.inl h1), fun h2 => hneither (Or.inr h2)⟩
  obtain ⟨δ₀, hδ₀, η, hη, N_coarse, hcoarse⟩ :=
    coarse_endpoint_bounds h h0A h0B hn₀ hr hκ_gt1 hκ_lt hκ (Int.natAbs L) C_const
  let Nseq : ℕ → ℕ :=
    Nat.rec (Classical.choose (hbad' (max N_coarse (max n₀ (max N_κ 10)))))
      (fun _ prev => Classical.choose (hbad' (prev + 1)))
  have hNseq_mono : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_succ_le (Classical.choose_spec (hbad' (Nseq j + 1))).1
  have hNseq_ge : ∀ j, max N_coarse (max n₀ (max N_κ 10)) ≤ Nseq j := by
    intro j
    have h0' := (Classical.choose_spec (hbad' (max N_coarse (max n₀ (max N_κ 10))))).1
    exact le_trans h0' (hNseq_mono.monotone (Nat.zero_le j))
  have hNseq_spec : ∀ j : ℕ, badAt (Nseq j) := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hbad' (max N_coarse (max n₀ (max N_κ 10))))).2
    | succ k => exact (Classical.choose_spec (hbad' (Nseq k + 1))).2
  have hside : ∀ j, maxBelow B (Nseq j) ≤ Nseq j / 2 ∨ maxBelow A (Nseq j) ≤ Nseq j / 2 := fun j => by
    have hΔ := (hNseq_spec j).1
    have hcross : crossing A B (Nseq j) ≤ C_const := by
      have hc := crossing_eq_excess_sub hr (by have := hNseq_ge j; omega : n₀ ≤ Nseq j)
      rw [hΔ] at hc; dsimp [C_const]; omega
    have hΔ_abs : |(count A (Nseq j) * count B (Nseq j) : ℤ) - Nseq j| ≤ (Int.natAbs L : ℤ) := by
      rw [hΔ, Int.abs_eq_natAbs]
    exact (hcoarse (Nseq j) (le_trans (le_max_left _ _) (hNseq_ge j)) hΔ_abs hcross).1
  by_cases hB_inf : ∀ k : ℕ, ∃ j ≥ k, maxBelow B (Nseq j) ≤ Nseq j / 2
  · let idx : ℕ → ℕ :=
      Nat.rec (Classical.choose (hB_inf 0)) (fun _ prev => Classical.choose (hB_inf (prev + 1)))
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (Classical.choose_spec (hB_inf (idx k + 1))).1
    have hidx_le : ∀ k, maxBelow B (Nseq (idx k)) ≤ Nseq (idx k) / 2 := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hB_inf 0)).2
      | succ m => exact (Classical.choose_spec (hB_inf (idx m + 1))).2
    exact exact_endpoint_contra (C_const := C_const) h h0A h0B hr hκ_gt1 hκ_lt hκ hδ₀ hε
      (fun k => Nseq (idx k)) (hNseq_mono.comp hidx_mono)
      (fun k => le_trans (le_max_right _ _) (hNseq_ge (idx k)))
      (fun k => (hNseq_spec (idx k)).1)
      (fun k => by
        have hc := crossing_eq_excess_sub hr (by have := hNseq_ge (idx k); omega : n₀ ≤ Nseq (idx k))
        rw [(hNseq_spec (idx k)).1] at hc; dsimp [C_const]; omega)
      (fun k => by
        have hΔ := (hNseq_spec (idx k)).1
        have hcross : crossing A B (Nseq (idx k)) ≤ C_const := by
          have hc := crossing_eq_excess_sub hr (by have := hNseq_ge (idx k); omega : n₀ ≤ Nseq (idx k))
          rw [hΔ] at hc; dsimp [C_const]; omega
        have hΔ_abs : |(count A (Nseq (idx k)) * count B (Nseq (idx k)) : ℤ) - Nseq (idx k)| ≤ (Int.natAbs L : ℤ) := by
          rw [hΔ, Int.abs_eq_natAbs]
        have hc := (hcoarse (Nseq (idx k)) (le_trans (le_max_left _ _) (hNseq_ge (idx k))) hΔ_abs hcross).2.2.1 (hidx_le k)
        exact ⟨hc.1, hc.2.1⟩)
      (fun k => (hNseq_spec (idx k)).2.1)
  · push Not at hB_inf
    obtain ⟨k₀, hk₀⟩ := hB_inf
    have hA_le : ∀ k : ℕ, maxBelow A (Nseq (k₀ + k)) ≤ Nseq (k₀ + k) / 2 := fun k =>
      (hside (k₀ + k)).resolve_left (not_le.mpr (hk₀ (k₀ + k) (by omega)))
    exact exact_endpoint_contra (C_const := C_const) h.symm h0B h0A
      (fun n hn => by rw [rep_comm]; exact hr n hn)
      hκ_gt1 hκ_lt
      (fun n hn => by simpa [mul_comm] using hκ n hn)
      hδ₀ hε
      (fun k => Nseq (k₀ + k))
      (hNseq_mono.comp (strictMono_nat_of_lt_succ fun k => by omega))
      (fun k => le_trans (le_max_right _ _) (hNseq_ge (k₀ + k)))
      (fun k => by simpa [mul_comm] using (hNseq_spec (k₀ + k)).1)
      (fun k => by
        rw [crossing_comm]
        have hc := crossing_eq_excess_sub hr (by have := hNseq_ge (k₀ + k); omega : n₀ ≤ Nseq (k₀ + k))
        rw [(hNseq_spec (k₀ + k)).1] at hc; dsimp [C_const]; omega)
      (fun k => by
        have hΔ := (hNseq_spec (k₀ + k)).1
        have hcross : crossing A B (Nseq (k₀ + k)) ≤ C_const := by
          have hc := crossing_eq_excess_sub hr (by have := hNseq_ge (k₀ + k); omega : n₀ ≤ Nseq (k₀ + k))
          rw [hΔ] at hc; dsimp [C_const]; omega
        have hΔ_abs : |(count A (Nseq (k₀ + k)) * count B (Nseq (k₀ + k)) : ℤ) - Nseq (k₀ + k)| ≤ (Int.natAbs L : ℤ) := by
          rw [hΔ, Int.abs_eq_natAbs]
        have hc := (hcoarse (Nseq (k₀ + k)) (le_trans (le_max_left _ _) (hNseq_ge (k₀ + k))) hΔ_abs hcross).2.2.2 (hA_le k)
        exact ⟨hc.1, hc.2.1⟩)
      (fun k => (hNseq_spec (k₀ + k)).2.2)

end

end AdditiveComplementsGap
