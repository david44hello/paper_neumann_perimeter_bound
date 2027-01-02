-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
public import NeumannPerim.Proofs.Comparison
public import NeumannPerim.Proofs.BoundaryPower
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Proposition 5.1: From Powers to Spectral Averages

Proves Proposition 5.1 (`proposition_tests`) of the paper using:
1. Smooth transform `f(t) = q(t⁻¹ - 1)` on `(0, 1]` vanishing near `0`.
2. Weighted Weierstrass polynomial approximation of `f''(t) / t^{m-2}` on `[0, 1]`
   integrated twice via monotonicity (`monotoneOn_of_deriv_nonneg`) to obtain
   `p₀(t) = ∑_{j=0}^K c_j t^{m+j}` with
   `|g''(t)| ≤ η m(m-1) t^{m-2}`, `|g'(t)| ≤ η m t^{m-1}`, `|g(t)| ≤ η t^m` (`g = f - p₀`).
3. Exact algebraic decomposition `f + p₀⁻ + φ_- = p₀⁺ + η t^m` and `φ_+ + φ_- = 2 η t^m`
   with all functions smooth and nondecreasing on `[0, 1]`, giving exact finite `opSpecTrace`
   additivity on both `A` and `T`.
4. Lemma 3.1 (`lemma_comparison`) -> `opSpecTrace A φ_+ ≤ opSpecTrace T φ_+` and
   `opSpecTrace T f ≤ neumannSpecTrace V q`, plus scalar Jensen on `A` for `φ_-`.
5. Iterated limit `h → 0⁺`, `ε → 0⁺`, `η → 0⁺` via Section 4 (`BoundaryPower.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NeumannPerim

/-! ## 1. Integrability of `(1 + ‖p‖²)^{-m}` and `q(‖p‖²)` on `Euc n` -/

/-- Integrability of `p ↦ (1 + ‖p‖²)^{-m}` on `ℝ^n` whenever `1 ≤ n` and `n < 2 * m`. -/
theorem integrable_one_add_norm_sq_rpow_neg {n m : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m) :
    Integrable (fun p : Euc n => (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))) := by
  set α : ℝ := (m : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hα_gt : (1 / 2 : ℝ) < α := by
    unfold α
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos, one_mul, mul_comm]
    exact_mod_cast hnm
  have h1d : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-α)) := by
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-α)) :=
      (continuous_const.add (continuous_id.pow 2)).rpow_const fun x =>
        Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hIcc : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-α)) (Set.Icc (-1 : ℝ) 1) :=
      hcont.integrableOn_Icc
    have hIoi : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-α)) (Set.Ioi (1 : ℝ)) := by
      have hrp : IntegrableOn (fun x : ℝ => x ^ (-(2 * α))) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hrp.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : (0 : ℝ) < x := lt_trans zero_lt_one hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc (1 + x ^ 2) ^ (-α) ≤ (x ^ 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = x ^ (-(2 * α)) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
            congr 1; push_cast; ring
    have hIio : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-α)) (Set.Iio (-1 : ℝ)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding
        (f := fun x : ℝ => (1 + x ^ 2) ^ (-α)) (s := Set.Iio (-1 : ℝ))
      have hpre : Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by
        ext x; simp
      rw [hpre] at hmp
      exact hmp.mp (hIoi.congr_fun (fun x _ => by simp) measurableSet_Ioi)
    rw [← integrableOn_univ]
    have huniv : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_or_ge x (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [huniv]
    exact (hIio.union hIcc).union hIoi
  have hprod : Integrable (fun f : Fin n → ℝ => ∏ i : Fin n, (1 + (f i) ^ 2) ^ (-α))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun _ (x : ℝ) => (1 + x ^ 2) ^ (-α))
      (μ := fun _ : Fin n => (volume : Measure ℝ)) fun _ => h1d
  have hdom : Integrable (fun p : Euc n => ∏ i : Fin n, (1 + (p i) ^ 2) ^ (-α)) := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    exact (hmp.integrable_comp_emb
      (g := fun f : Fin n → ℝ => ∏ i : Fin n, (1 + (f i) ^ 2) ^ (-α))
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr hprod
  have hcont_fn : Continuous (fun p : Euc n => (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun p =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖p‖ ^ 2).ne'
  refine hdom.mono' hcont_fn.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hprod_le : ∏ i : Fin n, (1 + (p i) ^ 2) ≤ (1 + ‖p‖ ^ 2) ^ n := by
    have hle_each : ∀ i : Fin n, 1 + (p i) ^ 2 ≤ 1 + ‖p‖ ^ 2 := fun i => by
      have hle : |p i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
      have hsq : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg (p i)) hle
        simpa [sq_abs, sq] using this
      linarith
    have hsub : ∀ s : Finset (Fin n), ∏ i ∈ s, (1 + (p i) ^ 2) ≤ ∏ _ ∈ s, (1 + ‖p‖ ^ 2) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hle_each a) ih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    calc ∏ i : Fin n, (1 + (p i) ^ 2)
        ≤ ∏ _ : Fin n, (1 + ‖p‖ ^ 2) := hsub Finset.univ
      _ = (1 + ‖p‖ ^ 2) ^ n := by rw [Finset.prod_const, Finset.card_fin]
  have hpos_prod : 0 < ∏ i : Fin n, (1 + (p i) ^ 2) :=
    Finset.prod_pos fun i _ => by positivity
  have hrpow_prod : (∏ i : Fin n, (1 + (p i) ^ 2)) ^ (-α) =
      ∏ i : Fin n, (1 + (p i) ^ 2) ^ (-α) := by
    have : ∀ s : Finset (Fin n), (∏ i ∈ s, (1 + (p i) ^ 2)) ^ (-α) =
        ∏ i ∈ s, (1 + (p i) ^ 2) ^ (-α) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ => by positivity), ih]
    exact this Finset.univ
  rw [← hrpow_prod]
  have hlhs : (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) = ((1 + ‖p‖ ^ 2) ^ n) ^ (-α) := by
    rw [← Real.rpow_natCast (1 + ‖p‖ ^ 2) n, ← Real.rpow_mul (by positivity)]
    congr 1
    unfold α
    field_simp [hn_pos.ne']
  rw [hlhs]
  exact Real.rpow_le_rpow_of_nonpos hpos_prod hprod_le (by linarith)

/-- Integrability of `p ↦ q(‖p‖²)` on `Euc n` for any `IsSmoothTestQ q`. -/
theorem integrable_testQ_norm_sq {n : ℕ} {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    Integrable (fun p : Euc n => q (‖p‖ ^ 2)) := by
  obtain ⟨M, hM, hq0⟩ := hq.2.2
  have hcont : Continuous (fun p : Euc n => q (‖p‖ ^ 2)) :=
    hq.1.continuous.comp (continuous_norm.pow 2)
  have hsupp : HasCompactSupport (fun p : Euc n => q (‖p‖ ^ 2)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc n) (Real.sqrt M)) fun p hp => ?_
    apply hq0
    have hgt : Real.sqrt M < ‖p‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg M) hgt.le
    simpa [Real.mul_self_sqrt hM.le, sq] using hsq
  exact hcont.integrable_of_hasCompactSupport hsupp

/-! ## 2. Smooth resolvent transform `f(t) = q(t⁻¹ - 1)` -/

/-- Transformed test function `f(t) = q(t⁻¹ - 1)` for `t > 0` and `0` for `t ≤ 0`. -/
def testTransform (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then q (t⁻¹ - 1) else 0

theorem testTransform_zero_on_Iic {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ t : ℝ, t ≤ δ → testTransform q t = 0 := by
  obtain ⟨M, hM, hq0⟩ := hq.2.2
  refine ⟨(1 + M)⁻¹, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith), ?_⟩
  intro t ht
  unfold testTransform
  split_ifs with hpos
  · apply hq0
    have hinv : 1 + M ≤ t⁻¹ := (le_inv_comm₀ hpos (by linarith)).mp ht
    linarith
  · rfl

theorem testTransform_zero {q : ℝ → ℝ} : testTransform q 0 = 0 := by
  simp [testTransform]

theorem testTransform_inv_one_add {q : ℝ → ℝ} (x : ℝ) (hx : 0 ≤ x) :
    testTransform q ((1 + x)⁻¹) = q x := by
  have hpos : 0 < (1 + x)⁻¹ := inv_pos.mpr (by linarith)
  simp [testTransform, hpos]

theorem contDiff_testTransform {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (testTransform q) := by
  obtain ⟨δ, hδ, _, hzero⟩ := testTransform_zero_on_Iic hq
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < δ
  · have heq : testTransform q =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact hzero x hx.le
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ ht
    have heq : testTransform q =ᶠ[𝓝 t] fun x => q (x⁻¹ - 1) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with x hx
      simp [testTransform, show 0 < x from hx]
    have hinv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : ℝ => x⁻¹ - 1) t :=
      (contDiffAt_inv ℝ ht_pos.ne').sub contDiffAt_const
    exact ((hq.1.contDiffAt).comp t hinv).congr_of_eventuallyEq heq

theorem deriv_testTransform_nonneg_on_Icc {q : ℝ → ℝ} (hq : IsSmoothTestQ q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ deriv (testTransform q) t := by
  have hIoo : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (testTransform q) μ := by
    intro μ hμ
    have heq : testTransform q =ᶠ[𝓝 μ] fun x => q (x⁻¹ - 1) := by
      filter_upwards [Ioi_mem_nhds hμ.1] with x hx
      simp [testTransform, show 0 < x from hx]
    rw [heq.deriv_eq]
    have hq_diff : HasDerivAt q (deriv q (μ⁻¹ - 1)) (μ⁻¹ - 1) :=
      (hq.1.differentiable (by simp) _).hasDerivAt
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(μ ^ 2)⁻¹) μ := by
      simpa using (hasDerivAt_inv hμ.1.ne').sub_const 1
    have hc := hq_diff.comp μ hinv
    change 0 ≤ deriv (q ∘ fun x => x⁻¹ - 1) μ
    rw [hc.deriv]
    have hpos : 0 < μ⁻¹ - 1 := by
      have : 1 < μ⁻¹ := (one_lt_inv₀ hμ.1).mpr hμ.2
      linarith
    have hle : deriv q (μ⁻¹ - 1) ≤ 0 := by
      refine le_of_tendsto hq_diff.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrp : 0 < r := hr
      rw [smul_eq_mul]
      have hqle : q (μ⁻¹ - 1 + r) ≤ q (μ⁻¹ - 1) := hq.2.1 _ _ hpos.le (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hrp.le) (by linarith)
    have hinv2 : 0 ≤ (μ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg μ)
    nlinarith
  have hcont : Continuous (deriv (testTransform q)) :=
    ((contDiff_testTransform hq).deriv' (n := (∞ : WithTop ℕ∞))).continuous
  by_cases ht0 : t = 0
  · subst ht0
    obtain ⟨δ, hδ, _, hzero⟩ := testTransform_zero_on_Iic hq
    have heq : testTransform q =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hδ] with x hx; exact hzero x hx.le
    rw [heq.deriv_eq, deriv_const]
  · by_cases ht1 : t = 1
    · subst ht1
      refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with μ hμ
      exact hIoo μ hμ
    · exact hIoo t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩

/-! ## 3. Weighted Weierstrass polynomial approximation integrated twice -/

/-- Polynomial `p₀(t) = ∑_{j=0}^K c_j t^{m+j}` with powers of degree at least `m`. -/
def highDegPoly (m K : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), c j * t ^ (m + j)

theorem contDiff_highDegPoly (m K : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (highDegPoly m K c) := by
  unfold highDegPoly
  have : ∀ s : Finset ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => ∑ j ∈ s, c j * t ^ (m + j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (contDiff_const : ContDiff ℝ _ (fun _ : ℝ => (0 : ℝ)))
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (contDiff_const.mul (contDiff_id.pow (m + a))).add ih
  exact this _

theorem highDegPoly_zero {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → ℝ) :
    highDegPoly m K c 0 = 0 := by
  unfold highDegPoly
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (by omega), mul_zero]

theorem hasDerivAt_highDegPoly (m K : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (highDegPoly m K c)
      (∑ j ∈ Finset.range (K + 1), c j * ((m + j : ℕ) : ℝ) * t ^ (m + j - 1)) t := by
  unfold highDegPoly
  have : ∀ s : Finset ℕ,
      HasDerivAt (fun x : ℝ => ∑ j ∈ s, c j * x ^ (m + j))
        (∑ j ∈ s, c j * ((m + j : ℕ) : ℝ) * t ^ (m + j - 1)) t := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      have hterm : HasDerivAt (fun x : ℝ => c a * x ^ (m + a))
          (c a * ((m + a : ℕ) : ℝ) * t ^ (m + a - 1)) t := by
        simpa [mul_assoc] using (hasDerivAt_pow (m + a) t).const_mul (c a)
      exact hterm.add ih
  exact this _

theorem hasDerivAt_deriv_highDegPoly {m : ℕ} (hm : 2 ≤ m) (K : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (highDegPoly m K c))
      (∑ j ∈ Finset.range (K + 1),
        c j * ((m + j : ℕ) : ℝ) * ((m + j - 1 : ℕ) : ℝ) * t ^ (m + j - 2)) t := by
  have heq : deriv (highDegPoly m K c) =
      fun x => ∑ j ∈ Finset.range (K + 1), c j * ((m + j : ℕ) : ℝ) * x ^ (m + j - 1) := by
    ext x; exact (hasDerivAt_highDegPoly m K c x).deriv
  rw [heq]
  have : ∀ s : Finset ℕ,
      HasDerivAt (fun x : ℝ => ∑ j ∈ s, c j * ((m + j : ℕ) : ℝ) * x ^ (m + j - 1))
        (∑ j ∈ s, c j * ((m + j : ℕ) : ℝ) * ((m + j - 1 : ℕ) : ℝ) * t ^ (m + j - 2)) t := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      have hterm : HasDerivAt (fun x : ℝ => c a * ((m + a : ℕ) : ℝ) * x ^ (m + a - 1))
          (c a * ((m + a : ℕ) : ℝ) * ((m + a - 1 : ℕ) : ℝ) * t ^ (m + a - 2)) t := by
        have h1 := (hasDerivAt_pow (m + a - 1) t).const_mul (c a * ((m + a : ℕ) : ℝ))
        have hsub : m + a - 1 - 1 = m + a - 2 := by omega
        rw [hsub] at h1
        simpa [mul_assoc] using h1
      exact hterm.add ih
  exact this _

theorem deriv_highDegPoly_zero {m : ℕ} (hm : 2 ≤ m) (K : ℕ) (c : ℕ → ℝ) :
    deriv (highDegPoly m K c) 0 = 0 := by
  rw [(hasDerivAt_highDegPoly m K c 0).deriv]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (by omega), mul_zero]

/-- **Weighted polynomial approximation (Proposition 5.1)**:
For every `m ≥ 2`, `η > 0`, and smooth nonincreasing compactly supported `q`, there exists
a polynomial `p₀(t) = ∑_{j=0}^K c_j t^{m+j}` of powers `≥ m` such that `g = testTransform q - p₀`
satisfies `|g''(t)| ≤ η m(m-1) t^{m-2}`, `|g'(t)| ≤ η m t^{m-1}`, and `|g(t)| ≤ η t^m` on `[0, 1]`. -/
theorem exists_poly_approx_high_deg {m : ℕ} (hm : 2 ≤ m) {q : ℝ → ℝ} (hq : IsSmoothTestQ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (c : ℕ → ℝ),
      let g := fun t => testTransform q t - highDegPoly m K c t
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv g) t| ≤ η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv g t| ≤ η * (m : ℝ) * t ^ (m - 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ η * t ^ m) := by
  obtain ⟨δ, hδ, _, hzero⟩ := testTransform_zero_on_Iic hq
  have hf_cd := contDiff_testTransform hq
  have hf1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv (testTransform q)) :=
    hf_cd.deriv' (n := (∞ : WithTop ℕ∞))
  have hf2_cont : Continuous (deriv (deriv (testTransform q))) :=
    (hf1_cd.deriv' (n := (∞ : WithTop ℕ∞))).continuous
  let w : ℝ → ℝ := fun t => if 0 < t then deriv (deriv (testTransform q)) t / t ^ (m - 2) else 0
  have hw_zero : ∀ t : ℝ, t < δ → w t = 0 := by
    intro t ht
    have hf0 : testTransform q =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx; exact hzero x hx.le
    have hd1 : deriv (testTransform q) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      hf0.deriv.mono fun x hx => by rw [hx, deriv_const]
    have hd2 : deriv (deriv (testTransform q)) t = 0 := by
      rw [hd1.deriv_eq, deriv_const]
    simp [w, hd2]
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t < δ
    · have heq : w =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with x hx; exact hw_zero x hx
      exact continuousAt_const.congr heq.symm
    · push Not at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ ht
      have heq : w =ᶠ[𝓝 t] fun x => deriv (deriv (testTransform q)) x / x ^ (m - 2) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with x hx; simp [w, show 0 < x from hx]
      exact (hf2_cont.continuousAt.div (continuousAt_id.pow _) (pow_ne_zero _ ht_pos.ne')).congr heq.symm
  have hε_pos : 0 < η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    have hm1 : (0 : ℝ) < (m : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    positivity
  let wC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x => w x.1, hw_cont.comp continuous_subtypeVal⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (0 : ℝ) 1 wC (η * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) hε_pos
  let K : ℕ := P.natDegree
  let c : ℕ → ℝ := fun j => P.coeff j / (((m + j : ℕ) : ℝ) * ((m + j - 1 : ℕ) : ℝ))
  let g : ℝ → ℝ := fun t => testTransform q t - highDegPoly m K c t
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g := hf_cd.sub (contDiff_highDegPoly m K c)
  have hg1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv g) :=
    hg_cd.deriv' (n := (∞ : WithTop ℕ∞))
  have hg0 : g 0 = 0 := by
    simp [g, testTransform_zero, highDegPoly_zero (by omega : 1 ≤ m)]
  have hdg0 : deriv g 0 = 0 := by
    have hsub1 : deriv g 0 = deriv (testTransform q) 0 - deriv (highDegPoly m K c) 0 :=
      deriv_fun_sub (hf_cd.differentiable (by simp) 0)
        ((contDiff_highDegPoly m K c).differentiable (by simp) 0)
    have hf10 : deriv (testTransform q) 0 = 0 := by
      have hf0 : testTransform q =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hδ] with x hx; exact hzero x hx.le
      rw [hf0.deriv_eq, deriv_const]
    rw [hsub1, hf10, deriv_highDegPoly_zero hm K c, sub_zero]
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |deriv (deriv g) t| ≤ η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) := by
    intro t ht
    have hg2 : deriv (deriv g) t = t ^ (m - 2) * (w t - P.eval t) := by
      have hsub1 : deriv g = fun s => deriv (testTransform q) s - deriv (highDegPoly m K c) s := by
        ext s
        exact deriv_fun_sub (hf_cd.differentiable (by simp) s)
          ((contDiff_highDegPoly m K c).differentiable (by simp) s)
      rw [hsub1, deriv_fun_sub (hf1_cd.differentiable (by simp) t)
        (hasDerivAt_deriv_highDegPoly hm K c t).differentiableAt,
        (hasDerivAt_deriv_highDegPoly hm K c t).deriv]
      have hpoly2 : (∑ j ∈ Finset.range (K + 1),
            c j * ((m + j : ℕ) : ℝ) * ((m + j - 1 : ℕ) : ℝ) * t ^ (m + j - 2)) =
          t ^ (m - 2) * P.eval t := by
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne1 : ((m + j : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((m + j - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + j - 1 ≠ 0)
        have hpow : t ^ (m + j - 2) = t ^ (m - 2) * t ^ j := by
          rw [← pow_add]; congr 1; omega
        simp only [c, hpow]
        field_simp [hne1, hne2]
      rw [hpoly2]
      by_cases ht0 : t = 0
      · subst ht0
        have hf20 : deriv (deriv (testTransform q)) 0 = 0 := by
          have hf0 : testTransform q =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hδ] with x hx; exact hzero x hx.le
          have hd1 : deriv (testTransform q) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
            hf0.deriv.mono fun x hx => by rw [hx, deriv_const]
          rw [hd1.deriv_eq, deriv_const]
        by_cases hm2 : m = 2
        · subst hm2; simp [w, hf20]
        · have hne : m - 2 ≠ 0 := by omega
          simp [hf20, zero_pow hne]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hwt : t ^ (m - 2) * w t = deriv (deriv (testTransform q)) t := by
          simp only [w, ht_pos, ite_true]
          field_simp [pow_ne_zero (m - 2) ht_pos.ne']
        linarith
    rw [hg2, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    have hP_bd : |w t - P.eval t| ≤ η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      have h2 := ContinuousMap.norm_coe_le_norm (wC - P.toContinuousMapOn (Set.Icc (0 : ℝ) 1)) ⟨t, ht⟩
      have h3 : ‖wC - P.toContinuousMapOn (Set.Icc (0 : ℝ) 1)‖ < η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
        rw [norm_sub_rev]; exact hP
      exact (show |w t - P.eval t| = ‖(wC - P.toContinuousMapOn (Set.Icc (0 : ℝ) 1)) ⟨t, ht⟩‖ by rfl).symm ▸
        h2.trans h3.le
    calc t ^ (m - 2) * |w t - P.eval t|
        ≤ t ^ (m - 2) * (η * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hP_bd (pow_nonneg ht.1 _)
      _ = η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) := by ring
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv g t| ≤ η * (m : ℝ) * t ^ (m - 1) := by
    have hd_pow : ∀ s : ℝ, HasDerivAt (fun x : ℝ => η * (m : ℝ) * x ^ (m - 1))
        (η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s ^ (m - 2)) s := fun s => by
      have h := (hasDerivAt_pow (m - 1) s).const_mul (η * (m : ℝ))
      have hsub : m - 1 - 1 = m - 2 := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    have hmono_sub : MonotoneOn (fun x : ℝ => η * (m : ℝ) * x ^ (m - 1) - deriv g x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul (continuous_id.pow _)).sub hg1_cd.continuous).continuousOn
        (fun s _ => ((hd_pow s).sub (hg1_cd.differentiable (by simp) s).hasDerivAt).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hd_s : deriv (fun x : ℝ => η * (m : ℝ) * x ^ (m - 1) - deriv g x) s =
          η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s ^ (m - 2) - deriv (deriv g) s :=
        ((hd_pow s).sub (hg1_cd.differentiable (by simp) s).hasDerivAt).deriv
      rw [hd_s]
      have hle := (abs_le.mp (h2 s (interior_subset hs))).2
      linarith
    have hmono_add : MonotoneOn (fun x : ℝ => η * (m : ℝ) * x ^ (m - 1) + deriv g x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul (continuous_id.pow _)).add hg1_cd.continuous).continuousOn
        (fun s _ => ((hd_pow s).add (hg1_cd.differentiable (by simp) s).hasDerivAt).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hd_s : deriv (fun x : ℝ => η * (m : ℝ) * x ^ (m - 1) + deriv g x) s =
          η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * s ^ (m - 2) + deriv (deriv g) s :=
        ((hd_pow s).add (hg1_cd.differentiable (by simp) s).hasDerivAt).deriv
      rw [hd_s]
      have hle := (abs_le.mp (h2 s (interior_subset hs))).1
      linarith
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsub0 : (0 : ℝ) ≤ η * (m : ℝ) * t ^ (m - 1) - deriv g t := by
      have := hmono_sub h0mem ht ht.1
      simpa [zero_pow (by omega : m - 1 ≠ 0), hdg0] using this
    have hadd0 : (0 : ℝ) ≤ η * (m : ℝ) * t ^ (m - 1) + deriv g t := by
      have := hmono_add h0mem ht ht.1
      simpa [zero_pow (by omega : m - 1 ≠ 0), hdg0] using this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ η * t ^ m := by
    have hd_pow : ∀ s : ℝ, HasDerivAt (fun x : ℝ => η * x ^ m) (η * (m : ℝ) * s ^ (m - 1)) s := fun s => by
      simpa [mul_assoc] using (hasDerivAt_pow m s).const_mul η
    have hmono_sub : MonotoneOn (fun x : ℝ => η * x ^ m - g x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul (continuous_id.pow m)).sub hg_cd.continuous).continuousOn
        (fun s _ => ((hd_pow s).sub (hg_cd.differentiable (by simp) s).hasDerivAt).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hd_s : deriv (fun x : ℝ => η * x ^ m - g x) s = η * (m : ℝ) * s ^ (m - 1) - deriv g s :=
        ((hd_pow s).sub (hg_cd.differentiable (by simp) s).hasDerivAt).deriv
      rw [hd_s]
      have hle := (abs_le.mp (h1 s (interior_subset hs))).2
      linarith
    have hmono_add : MonotoneOn (fun x : ℝ => η * x ^ m + g x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul (continuous_id.pow m)).add hg_cd.continuous).continuousOn
        (fun s _ => ((hd_pow s).add (hg_cd.differentiable (by simp) s).hasDerivAt).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hd_s : deriv (fun x : ℝ => η * x ^ m + g x) s = η * (m : ℝ) * s ^ (m - 1) + deriv g s :=
        ((hd_pow s).add (hg_cd.differentiable (by simp) s).hasDerivAt).deriv
      rw [hd_s]
      have hle := (abs_le.mp (h1 s (interior_subset hs))).1
      linarith
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsub0 : (0 : ℝ) ≤ η * t ^ m - g t := by
      have := hmono_sub h0mem ht ht.1
      simpa [zero_pow (by omega : m ≠ 0), hg0] using this
    have hadd0 : (0 : ℝ) ≤ η * t ^ m + g t := by
      have := hmono_add h0mem ht ht.1
      simpa [zero_pow (by omega : m ≠ 0), hg0] using this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨K, c, h2, h1, h0⟩

/-! ## 4. Operator trace helpers for finite polynomial combinations -/

theorem opSpecTrace_le_of_deriv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, deriv f μ ≤ C * deriv g μ) :
    opSpecTrace T f ≤ ENNReal.ofReal C * opSpecTrace T g := by
  unfold opSpecTrace
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun μ hμ => ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hderiv μ hμ)

theorem opSpecTrace_pow_le_const_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    opSpecTrace T (fun t => t ^ (m + j)) ≤
      ENNReal.ofReal (((m + j : ℕ) : ℝ) / (m : ℝ)) * opSpecTrace T (fun t => t ^ m) := by
  refine opSpecTrace_le_of_deriv_le T (by positivity) fun μ hμ => ?_
  rw [(hasDerivAt_pow (m + j) μ).deriv, (hasDerivAt_pow m μ).deriv]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow : μ ^ (m + j - 1) ≤ μ ^ (m - 1) := by
    have heq : m + j - 1 = (m - 1) + j := by omega
    rw [heq, pow_add]
    have hle1 : μ ^ j ≤ 1 := pow_le_one₀ hμ.1.le hμ.2.le
    nlinarith [pow_nonneg hμ.1.le (m - 1)]
  have hrhs : ((m + j : ℕ) : ℝ) / (m : ℝ) * ((m : ℝ) * μ ^ (m - 1)) =
      ((m + j : ℕ) : ℝ) * μ ^ (m - 1) := by
    field_simp [hm_pos.ne']
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem opSpecTrace_highDegPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {m : ℕ} (_hm : 1 ≤ m) (K : ℕ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    opSpecTrace T (highDegPoly m K c) =
      ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (c j) * opSpecTrace T (fun t => t ^ (m + j)) := by
  unfold highDegPoly
  have : ∀ s : Finset ℕ,
      opSpecTrace T (fun t => ∑ j ∈ s, c j * t ^ (m + j)) =
        ∑ j ∈ s, ENNReal.ofReal (c j) * opSpecTrace T (fun t => t ^ (m + j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp [opSpecTrace]
    | cons a s has ih =>
      simp only [Finset.sum_cons]
      have hterm : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (fun t : ℝ => c a * t ^ (m + a)) μ ∧
          0 ≤ deriv (fun t : ℝ => c a * t ^ (m + a)) μ := by
        intro μ hμ
        have hd := (hasDerivAt_pow (m + a) μ).const_mul (c a)
        exact ⟨hd.differentiableAt, by
          rw [hd.deriv]
          exact mul_nonneg (hc a) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ.1.le _))⟩
      have hrest : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (fun t : ℝ => ∑ j ∈ s, c j * t ^ (m + j)) μ ∧
          0 ≤ deriv (fun t : ℝ => ∑ j ∈ s, c j * t ^ (m + j)) μ := by
        intro μ hμ
        have hd : HasDerivAt (fun t : ℝ => ∑ j ∈ s, c j * t ^ (m + j))
            (∑ j ∈ s, c j * ((m + j : ℕ) : ℝ) * μ ^ (m + j - 1)) μ := by
          clear ih has
          induction s using Finset.cons_induction with
          | empty => simpa using hasDerivAt_const μ (0 : ℝ)
          | cons b t _ ih2 =>
            simp only [Finset.sum_cons]
            have hterm : HasDerivAt (fun x : ℝ => c b * x ^ (m + b))
                (c b * ((m + b : ℕ) : ℝ) * μ ^ (m + b - 1)) μ := by
              simpa [mul_assoc] using (hasDerivAt_pow (m + b) μ).const_mul (c b)
            exact hterm.add ih2
        exact ⟨hd.differentiableAt, by
          rw [hd.deriv]
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (hc j) (Nat.cast_nonneg _)) (pow_nonneg hμ.1.le _)⟩
      rw [opSpecTrace_add T hterm hrest, opSpecTrace_const_mul T (hc a), ih]
  exact this _

theorem opSpecTrace_highDegPoly_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hfin : opSpecTrace T (fun t => t ^ m) ≠ ⊤) :
    opSpecTrace T (highDegPoly m K c) ≠ ⊤ := by
  rw [opSpecTrace_highDegPoly T hm K hc]
  refine ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
  have hle := opSpecTrace_pow_le_const_mul T hm j
  have hpow_lt : opSpecTrace T (fun t => t ^ (m + j)) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow_lt

/-! ## 5. Proof of Proposition 5.1 (`proposition_tests`) -/

/-- **Proposition 5.1 (`tests`)**: For every `d ≥ 2`, finite-volume finite-perimeter open set
`Ω ⊂ ℝ^d`, and smooth nonincreasing compactly supported `q : [0, ∞) → ℝ`,
`liminf_{h → 0⁺} h^{d-1} (Tr q(H_{h⁻¹ Ω}) - |h⁻¹ Ω| (2π)^{-d} ∫_{ℝ^d} q(|p|²) dp)`
`≥ (Per(Ω) / 4) * (2π)^{-(d-1)} ∫_{ℝ^{d-1}} q(|p|²) dp`. -/
theorem proposition_tests {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    (((perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) : ℝ) : EReal) ≤
      Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
  have hd0 : 0 < d := dim_pos_of_two_le hd
  have hd1 : 1 ≤ d - 1 := by omega
  set m : ℕ := d + 2
  have hm_d : d < 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hf_cd := contDiff_testTransform hq
  -- Choose the constant C_err multiplying η in the final bound
  set Bm : ℝ := resolventBoundaryConst d m
  set A0m : ℝ := ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace hd0 s)
  -- Show that for every η > 0, `L - η * C_err ≤ liminf`
  have hη_bound : ∀ η : ℝ, 0 < η →
      (((perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
          ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) -
        η * (perReal Ω * ((1 / 2 : ℝ) * Bm + 2 * A0m)) : ℝ) : EReal) ≤
      Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
    intro η hη
    obtain ⟨K, c, hg2, hg1, hg0⟩ := exists_poly_approx_high_deg hm2 hq hη
    let p0 : ℝ → ℝ := highDegPoly m K c
    let cPos : ℕ → ℝ := fun j => max (c j) 0
    let cNeg : ℕ → ℝ := fun j => max (-c j) 0
    let pPos : ℝ → ℝ := highDegPoly m K cPos
    let pNeg : ℝ → ℝ := highDegPoly m K cNeg
    have hcPos : ∀ j, 0 ≤ cPos j := fun j => le_max_right _ _
    have hcNeg : ∀ j, 0 ≤ cNeg j := fun j => le_max_right _ _
    have hc_split : ∀ j, c j = cPos j - cNeg j := fun j => by
      dsimp only [cPos, cNeg]
      rcases le_total 0 (c j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hp_split : ∀ t, p0 t = pPos t - pNeg t := fun t => by
      simp only [p0, pPos, pNeg, highDegPoly, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_split j]; ring
    let g : ℝ → ℝ := fun t => testTransform q t - p0 t
    let phiPos : ℝ → ℝ := fun t => η * t ^ m + g t
    let phiNeg : ℝ → ℝ := fun t => η * t ^ m - g t
    have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g := hf_cd.sub (contDiff_highDegPoly m K c)
    have hphiPos_cd : ContDiff ℝ (∞ : WithTop ℕ∞) phiPos :=
      (contDiff_const.mul (contDiff_id.pow m)).add hg_cd
    have hphiNeg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) phiNeg :=
      (contDiff_const.mul (contDiff_id.pow m)).sub hg_cd
    have hderiv_pow : ∀ t : ℝ, HasDerivAt (fun x : ℝ => η * x ^ m) (η * (m : ℝ) * t ^ (m - 1)) t :=
      fun t => by simpa [mul_assoc] using (hasDerivAt_pow m t).const_mul η
    have hderiv2_pow : ∀ t : ℝ, HasDerivAt (deriv (fun x : ℝ => η * x ^ m))
        (η * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2)) t := fun t => by
      have heq : deriv (fun x : ℝ => η * x ^ m) = fun x => η * (m : ℝ) * x ^ (m - 1) := by
        ext x; exact (hderiv_pow x).deriv
      rw [heq]
      have h := (hasDerivAt_pow (m - 1) t).const_mul (η * (m : ℝ))
      have hsub : m - 1 - 1 = m - 2 := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    have hderiv_phiPos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ deriv phiPos t ∧ deriv phiPos t ≤ 2 * η * (m : ℝ) * t ^ (m - 1) := by
      intro t ht
      have hd_eq : deriv phiPos t = η * (m : ℝ) * t ^ (m - 1) + deriv g t :=
        ((hderiv_pow t).add (hg_cd.differentiable (by simp) t).hasDerivAt).deriv
      rw [hd_eq]
      have hb := abs_le.mp (hg1 t ht)
      exact ⟨by linarith, by linarith⟩
    have hderiv_phiNeg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ deriv phiNeg t ∧ deriv phiNeg t ≤ 2 * η * (m : ℝ) * t ^ (m - 1) := by
      intro t ht
      have hd_eq : deriv phiNeg t = η * (m : ℝ) * t ^ (m - 1) - deriv g t :=
        ((hderiv_pow t).sub (hg_cd.differentiable (by simp) t).hasDerivAt).deriv
      rw [hd_eq]
      have hb := abs_le.mp (hg1 t ht)
      exact ⟨by linarith, by linarith⟩
    have hderiv2_phiNeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (deriv phiNeg) t := by
      intro t ht
      have hsub : deriv phiNeg = fun s => deriv (fun x : ℝ => η * x ^ m) s - deriv g s := by
        ext s
        exact deriv_fun_sub (hderiv_pow s).differentiableAt (hg_cd.differentiable (by simp) s)
      rw [hsub, deriv_fun_sub (hderiv2_pow t).differentiableAt
        ((hg_cd.deriv' (n := (∞ : WithTop ℕ∞))).differentiable (by simp) t),
        (hderiv2_pow t).deriv]
      have hb := abs_le.mp (hg2 t ht)
      linarith
    have hphiNeg_zero : phiNeg 0 = 0 := by
      simp [phiNeg, g, testTransform_zero, p0, highDegPoly_zero hm1, zero_pow (by omega : m ≠ 0)]
    have hphiNeg_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, phiNeg t ≤ (2 * η) * t ^ m := by
      intro t ht
      have hb := abs_le.mp (hg0 t ht)
      dsimp only [phiNeg]; linarith
    -- For fixed ε > 0 and h > 0, prove the exact lower bound on `normalizedTestExcess Ω q h`
    have hε_liminf : ∀ ε : ℝ, 0 < ε →
        (((∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
              ∫ s in Set.Ioi (0 : ℝ),
                (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s)))) -
          η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace hd0 s)) -
          η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace hd0 s)) : ℝ) : EReal) ≤
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
      intro ε hε
      let lowerRHS : ℝ → ℝ := fun h =>
        (∑ j ∈ Finset.range (K + 1), c j *
          (h ^ ((d : ℝ) - 1) *
            ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ (m + j))).toReal -
              vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j)))) -
        η * (h ^ ((d : ℝ) - 1) *
          ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ m)).toReal -
            (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal)) -
        η * (h ^ ((d : ℝ) - 1) *
          (vol (dilateSet h⁻¹ Ω) * resolventVolConst d m -
            (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal))
      -- Step A: For every h > 0, `(lowerRHS h : EReal) ≤ normalizedTestExcess Ω q h`
      have hpw : ∀ h : ℝ, 0 < h → (lowerRHS h : EReal) ≤ normalizedTestExcess Ω q h := by
        intro h hh
        unfold normalizedTestExcess
        by_cases htop : neumannSpecTrace (dilateSet h⁻¹ Ω) q = ⊤
        · simp [htop]
        simp only [htop, ite_false]
        rw [EReal.coe_le_coe_iff]
        set hmV := measurableSet_dilateSet_inv h hΩ.1
        set A := A_on hmV
        set T := T_on hmV (hBG.heatOp ε)
        have hcomp := lemma_comparison (isOpen_dilateSet (r := h⁻¹) hΩ.1) (hBG.heatOp_sa_contraction ε hε)
        have hfinA := (hBG.power_trace_finite m hm_d hm2 ε h hε hh).1
        have hfinT := (hBG.power_trace_finite m hm_d hm2 ε h hε hh).2
        -- Finiteness of all opSpecTrace terms on A and T
        have hfin_pow : ∀ (K_op : L2Space (dilateSet h⁻¹ Ω) →L[ℂ] L2Space (dilateSet h⁻¹ Ω)),
            opSpecTrace K_op (fun t => t ^ m) ≠ ⊤ →
            ∀ j, opSpecTrace K_op (fun t => t ^ (m + j)) ≠ ⊤ := fun K_op hK j =>
          ne_of_lt ((opSpecTrace_pow_le_const_mul K_op hm1 j).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top))
        have hfin_phiPos : ∀ (K_op : L2Space (dilateSet h⁻¹ Ω) →L[ℂ] L2Space (dilateSet h⁻¹ Ω)),
            opSpecTrace K_op (fun t => t ^ m) ≠ ⊤ → opSpecTrace K_op phiPos ≠ ⊤ := fun K_op hK => by
          have hle : opSpecTrace K_op phiPos ≤ ENNReal.ofReal (2 * η) * opSpecTrace K_op (fun t => t ^ m) := by
            refine opSpecTrace_le_of_deriv_le K_op (by positivity) fun μ hμ => ?_
            rw [(hasDerivAt_pow m μ).deriv]
            have := (hderiv_phiPos μ ⟨hμ.1.le, hμ.2.le⟩).2
            linarith
          exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top))
        have hfin_phiNeg : ∀ (K_op : L2Space (dilateSet h⁻¹ Ω) →L[ℂ] L2Space (dilateSet h⁻¹ Ω)),
            opSpecTrace K_op (fun t => t ^ m) ≠ ⊤ → opSpecTrace K_op phiNeg ≠ ⊤ := fun K_op hK => by
          have hle : opSpecTrace K_op phiNeg ≤ ENNReal.ofReal (2 * η) * opSpecTrace K_op (fun t => t ^ m) := by
            refine opSpecTrace_le_of_deriv_le K_op (by positivity) fun μ hμ => ?_
            rw [(hasDerivAt_pow m μ).deriv]
            have := (hderiv_phiNeg μ ⟨hμ.1.le, hμ.2.le⟩).2
            linarith
          exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top))
        have hfin_pPosT : opSpecTrace T pPos ≠ ⊤ := opSpecTrace_highDegPoly_ne_top T hm1 K hcPos hfinT
        have hfin_pNegT : opSpecTrace T pNeg ≠ ⊤ := opSpecTrace_highDegPoly_ne_top T hm1 K hcNeg hfinT
        have hfin_fT : opSpecTrace T (testTransform q) ≠ ⊤ := by
          have hle := opSpecTrace_le_neumannSpecTrace (dilateSet h⁻¹ Ω) hcomp.2.2 hq
          exact ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.mpr htop))
        -- Trace identity 1 on T: Tr_T(f) + Tr_T(pNeg) + Tr_T(phiNeg) = Tr_T(pPos) + η Tr_T(t^m)
        have hT_id1 : (opSpecTrace T (testTransform q)).toReal + (opSpecTrace T pNeg).toReal +
            (opSpecTrace T phiNeg).toReal =
            (opSpecTrace T pPos).toReal + η * (opSpecTrace T (fun t => t ^ m)).toReal := by
          have hfun : (fun t => (testTransform q t + pNeg t) + phiNeg t) =
              fun t => pPos t + η * t ^ m := by
            ext t; dsimp only [phiNeg, g]; rw [hp_split t]; ring
          have hf_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (testTransform q) μ ∧ 0 ≤ deriv (testTransform q) μ :=
            fun μ hμ => ⟨hf_cd.differentiable (by simp) μ, deriv_testTransform_nonneg_on_Icc hq ⟨hμ.1.le, hμ.2.le⟩⟩
          have hpNeg_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ pNeg μ ∧ 0 ≤ deriv pNeg μ := fun μ hμ =>
            ⟨(hasDerivAt_highDegPoly m K cNeg μ).differentiableAt, by
              rw [(hasDerivAt_highDegPoly m K cNeg μ).deriv]
              exact Finset.sum_nonneg fun j _ => by have := hcNeg j; have := hμ.1.le; positivity⟩
          have hpPos_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ pPos μ ∧ 0 ≤ deriv pPos μ := fun μ hμ =>
            ⟨(hasDerivAt_highDegPoly m K cPos μ).differentiableAt, by
              rw [(hasDerivAt_highDegPoly m K cPos μ).deriv]
              exact Finset.sum_nonneg fun j _ => by have := hcPos j; have := hμ.1.le; positivity⟩
          have hphiNeg_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ phiNeg μ ∧ 0 ≤ deriv phiNeg μ := fun μ hμ =>
            ⟨hphiNeg_cd.differentiable (by simp) μ, (hderiv_phiNeg μ ⟨hμ.1.le, hμ.2.le⟩).1⟩
          have hfpN_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
              DifferentiableAt ℝ (fun t => testTransform q t + pNeg t) μ ∧
              0 ≤ deriv (fun t => testTransform q t + pNeg t) μ := fun μ hμ =>
            ⟨(hf_d μ hμ).1.add (hpNeg_d μ hμ).1, by
              rw [deriv_fun_add (hf_d μ hμ).1 (hpNeg_d μ hμ).1]
              linarith [(hf_d μ hμ).2, (hpNeg_d μ hμ).2]⟩
          have hpow_d : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
              DifferentiableAt ℝ (fun t : ℝ => η * t ^ m) μ ∧ 0 ≤ deriv (fun t : ℝ => η * t ^ m) μ := fun μ hμ =>
            ⟨(hderiv_pow μ).differentiableAt, by rw [(hderiv_pow μ).deriv]; have := hμ.1.le; positivity⟩
          have heq_tr : opSpecTrace T (testTransform q) + opSpecTrace T pNeg + opSpecTrace T phiNeg =
              opSpecTrace T pPos + ENNReal.ofReal η * opSpecTrace T (fun t => t ^ m) := by
            rw [← opSpecTrace_add T hf_d hpNeg_d, ← opSpecTrace_add T hfpN_d hphiNeg_d, hfun,
              opSpecTrace_add T hpPos_d hpow_d, opSpecTrace_const_mul T hη.le]
          have htoR := congrArg ENNReal.toReal heq_tr
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_fT, hfin_pNegT⟩) (hfin_phiNeg T hfinT),
            ENNReal.toReal_add hfin_fT hfin_pNegT,
            ENNReal.toReal_add hfin_pPosT (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinT),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at htoR
          exact htoR
        -- Trace identity 2 on K ∈ {A, T}: Tr_K(phiPos) + Tr_K(phiNeg) = 2 η Tr_K(t^m)
        have hphi_sum : ∀ (K_op : L2Space (dilateSet h⁻¹ Ω) →L[ℂ] L2Space (dilateSet h⁻¹ Ω)),
            opSpecTrace K_op (fun t => t ^ m) ≠ ⊤ →
            (opSpecTrace K_op phiPos).toReal + (opSpecTrace K_op phiNeg).toReal =
            2 * η * (opSpecTrace K_op (fun t => t ^ m)).toReal := by
          intro K_op hK
          have hfun : (fun t => phiPos t + phiNeg t) = fun t => (2 * η) * t ^ m := by
            ext t; dsimp only [phiPos, phiNeg]; ring
          have h1 : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ phiPos μ ∧ 0 ≤ deriv phiPos μ := fun μ hμ =>
            ⟨hphiPos_cd.differentiable (by simp) μ, (hderiv_phiPos μ ⟨hμ.1.le, hμ.2.le⟩).1⟩
          have h2 : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ phiNeg μ ∧ 0 ≤ deriv phiNeg μ := fun μ hμ =>
            ⟨hphiNeg_cd.differentiable (by simp) μ, (hderiv_phiNeg μ ⟨hμ.1.le, hμ.2.le⟩).1⟩
          have heq_tr : opSpecTrace K_op phiPos + opSpecTrace K_op phiNeg =
              ENNReal.ofReal (2 * η) * opSpecTrace K_op (fun t => t ^ m) := by
            rw [← opSpecTrace_add K_op h1 h2, hfun, opSpecTrace_const_mul K_op (by positivity)]
          have htoR := congrArg ENNReal.toReal heq_tr
          rw [ENNReal.toReal_add (hfin_phiPos K_op hK) (hfin_phiNeg K_op hK),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoR
          exact htoR
        -- Expand `Tr_T(pPos) - Tr_T(pNeg) = ∑ c_j Tr_T(t^{m+j})`
        have hp_tr_diff : (opSpecTrace T pPos).toReal - (opSpecTrace T pNeg).toReal =
            ∑ j ∈ Finset.range (K + 1), c j * (opSpecTrace T (fun t => t ^ (m + j))).toReal := by
          have h1 : (opSpecTrace T pPos).toReal =
              ∑ j ∈ Finset.range (K + 1), cPos j * (opSpecTrace T (fun t => t ^ (m + j))).toReal := by
            rw [opSpecTrace_highDegPoly T hm1 K hcPos, ENNReal.toReal_sum (fun j _ =>
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_pow T hfinT j))]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcPos j)]
          have h2 : (opSpecTrace T pNeg).toReal =
              ∑ j ∈ Finset.range (K + 1), cNeg j * (opSpecTrace T (fun t => t ^ (m + j))).toReal := by
            rw [opSpecTrace_highDegPoly T hm1 K hcNeg, ENNReal.toReal_sum (fun j _ =>
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_pow T hfinT j))]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcNeg j)]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc_split j]; ring
        -- Monotonicity bounds from Lemma 3.1
        have hmono_f : (opSpecTrace T (testTransform q)).toReal ≤ (neumannSpecTrace (dilateSet h⁻¹ Ω) q).toReal :=
          ENNReal.toReal_mono htop (opSpecTrace_le_neumannSpecTrace (dilateSet h⁻¹ Ω) hcomp.2.2 hq)
        have hmono_phi : (opSpecTrace A phiPos).toReal ≤ (opSpecTrace T phiPos).toReal :=
          ENNReal.toReal_mono (hfin_phiPos T hfinT) (opSpecTrace_mono hcomp.2.1 phiPos)
        -- Scalar Jensen on A for `phiNeg`
        have hjensen_enn := hBG.jensen_compression m hm_d hm2 h hh phiNeg (2 * η)
          (hphiNeg_cd.of_le (by simp)) hphiNeg_zero
          (fun t ht => (hderiv_phiNeg t ht).1) hderiv2_phiNeg hphiNeg_le
        have hjensen_int : (∫ p : Euc d, phiNeg ((1 + ‖p‖ ^ 2)⁻¹)) =
            η * (∫ p : Euc d, (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))) -
            (∫ p : Euc d, q (‖p‖ ^ 2)) +
            ∑ j ∈ Finset.range (K + 1), c j * (∫ p : Euc d, (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) := by
          have hint_pow : ∀ k : ℕ, d < 2 * k → Integrable (fun p : Euc d => (1 + ‖p‖ ^ 2) ^ (-(k : ℝ))) :=
            fun k hk => integrable_one_add_norm_sq_rpow_neg (by omega) hk
          have hint_q : Integrable (fun p : Euc d => q (‖p‖ ^ 2)) := integrable_testQ_norm_sq hq
          have hint_p0 : Integrable (fun p : Euc d => p0 ((1 + ‖p‖ ^ 2)⁻¹)) := by
            have hrew : (fun p : Euc d => p0 ((1 + ‖p‖ ^ 2)⁻¹)) =
                fun p => ∑ j ∈ Finset.range (K + 1), c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
              ext p; simp only [p0, highDegPoly]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
            rw [hrew]
            have : ∀ s : Finset ℕ, Integrable (fun p : Euc d => ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s _ ih =>
                simp only [Finset.sum_cons]
                exact ((hint_pow (m + a) (by omega)).const_mul (c a)).add ih
            exact this _
          have hrew_phi : (fun p : Euc d => phiNeg ((1 + ‖p‖ ^ 2)⁻¹)) =
              fun p => (η * (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) - q (‖p‖ ^ 2)) + p0 ((1 + ‖p‖ ^ 2)⁻¹) := by
            ext p
            dsimp only [phiNeg, g]
            rw [testTransform_inv_one_add _ (sq_nonneg ‖p‖), inv_pow,
              ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
            ring
          have hsub_int : Integrable (fun p : Euc d => η * (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) - q (‖p‖ ^ 2)) :=
            ((hint_pow m hm_d).const_mul η).sub hint_q
          rw [hrew_phi, integral_add hsub_int hint_p0,
            integral_sub ((hint_pow m hm_d).const_mul η) hint_q, integral_const_mul]
          congr 1
          have hrew_p0 : (fun p : Euc d => p0 ((1 + ‖p‖ ^ 2)⁻¹)) =
              fun p => ∑ j ∈ Finset.range (K + 1), c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
            ext p; simp only [p0, highDegPoly]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
          rw [hrew_p0]
          have : ∀ s : Finset ℕ,
              (∫ p : Euc d, ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) =
              ∑ j ∈ s, c j * ∫ p : Euc d, (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s has ih =>
              simp only [Finset.sum_cons]
              have hs_int : Integrable (fun p : Euc d => ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) := by
                clear ih has
                induction s using Finset.cons_induction with
                | empty => simp
                | cons b t _ ih2 =>
                  simp only [Finset.sum_cons]
                  exact ((hint_pow (m + b) (by omega)).const_mul (c b)).add ih2
              rw [integral_add ((hint_pow (m + a) (by omega)).const_mul (c a)) hs_int,
                integral_const_mul, ih]
          exact this _
        have hjensen_nn : 0 ≤ vol (dilateSet h⁻¹ Ω) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, phiNeg ((1 + ‖p‖ ^ 2)⁻¹)) := by
          refine mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) ?_)
          refine integral_nonneg fun p => ?_
          have ht : (1 + ‖p‖ ^ 2)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖p‖])⟩
          have hb := abs_le.mp (hg0 _ ht)
          change 0 ≤ η * (1 + ‖p‖ ^ 2)⁻¹ ^ m - (testTransform q (1 + ‖p‖ ^ 2)⁻¹ - highDegPoly m K c (1 + ‖p‖ ^ 2)⁻¹)
          dsimp only at hb
          linarith [hb.2]
        have hjensen_real : (opSpecTrace A phiNeg).toReal ≤
            η * (vol (dilateSet h⁻¹ Ω) * resolventVolConst d m) -
            vol (dilateSet h⁻¹ Ω) * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, q (‖p‖ ^ 2)) +
            ∑ j ∈ Finset.range (K + 1), c j * (vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j)) := by
          have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hjensen_enn
          rw [ENNReal.toReal_ofReal hjensen_nn, hjensen_int] at htoR
          refine htoR.trans_eq ?_
          unfold resolventVolConst
          rw [mul_add, mul_sub, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
        -- Combine everything!
        have hsum_T := hphi_sum T hfinT
        have hsum_A := hphi_sum A hfinA
        have hcomb : (opSpecTrace T (testTransform q)).toReal -
              vol (dilateSet h⁻¹ Ω) * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, q (‖p‖ ^ 2)) ≥
            (∑ j ∈ Finset.range (K + 1), c j *
              ((opSpecTrace T (fun t => t ^ (m + j))).toReal -
                vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))) -
            η * ((opSpecTrace T (fun t => t ^ m)).toReal - (opSpecTrace A (fun t => t ^ m)).toReal) -
            η * (vol (dilateSet h⁻¹ Ω) * resolventVolConst d m - (opSpecTrace A (fun t => t ^ m)).toReal) := by
          have hsum_eq : (∑ j ∈ Finset.range (K + 1), c j *
                ((opSpecTrace T (fun t => t ^ (m + j))).toReal -
                  vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))) =
              (∑ j ∈ Finset.range (K + 1), c j * (opSpecTrace T (fun t => t ^ (m + j))).toReal) -
              (∑ j ∈ Finset.range (K + 1), c j * (vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum_eq]
          linarith
        have hh_pow : 0 ≤ h ^ ((d : ℝ) - 1) := Real.rpow_nonneg hh.le _
        have hmul := mul_le_mul_of_nonneg_left (hcomb.trans (sub_le_sub_right hmono_f _)) hh_pow
        refine le_trans ?_ hmul
        dsimp only [lowerRHS]
        have hdist : h ^ ((d : ℝ) - 1) *
            (∑ j ∈ Finset.range (K + 1), c j *
              ((opSpecTrace T (fun t => t ^ (m + j))).toReal -
                vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))) =
            ∑ j ∈ Finset.range (K + 1), c j *
              (h ^ ((d : ℝ) - 1) *
                ((opSpecTrace T (fun t => t ^ (m + j))).toReal -
                  vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        apply le_of_eq
        symm
        rw [mul_sub, mul_sub, hdist]
        change _ = (∑ j ∈ Finset.range (K + 1), c j *
            (h ^ ((d : ℝ) - 1) *
              ((opSpecTrace T (fun t => t ^ (m + j))).toReal -
                vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j)))) -
          η * (h ^ ((d : ℝ) - 1) *
            ((opSpecTrace T (fun t => t ^ m)).toReal - (opSpecTrace A (fun t => t ^ m)).toReal)) -
          η * (h ^ ((d : ℝ) - 1) *
            (vol (dilateSet h⁻¹ Ω) * resolventVolConst d m - (opSpecTrace A (fun t => t ^ m)).toReal))
        ring
      -- Step B: lowerRHS h tends to the ε-limit as h → 0⁺
      have hlim_lower : Tendsto lowerRHS (𝓝[>] (0 : ℝ))
          (𝓝 ((∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
                ∫ s in Set.Ioi (0 : ℝ),
                  (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s)))) -
            η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace hd0 s)) -
            η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace hd0 s)))) := by
        have hsum_t : Tendsto
            (fun h : ℝ => ∑ j ∈ Finset.range (K + 1), c j *
              (h ^ ((d : ℝ) - 1) *
                ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ (m + j))).toReal -
                  vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))))
            (𝓝[>] (0 : ℝ))
            (𝓝 (∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
              ∫ s in Set.Ioi (0 : ℝ),
                (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s))))) := by
          have : ∀ s : Finset ℕ, Tendsto
              (fun h : ℝ => ∑ j ∈ s, c j *
                (h ^ ((d : ℝ) - 1) *
                  ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ (m + j))).toReal -
                    vol (dilateSet h⁻¹ Ω) * resolventVolConst d (m + j))))
              (𝓝[>] (0 : ℝ))
              (𝓝 (∑ j ∈ s, c j * (perReal Ω *
                ∫ s in Set.Ioi (0 : ℝ),
                  (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s))))) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a t _ ih =>
              simp only [Finset.sum_cons]
              exact ((power_inner_limit hd hΩ hΩ_per hBV hBG (by omega) (by omega) hε).const_mul (c a)).add ih
          exact this _
        have hcorr_t := (correction_power_limit hd hΩ hΩ_per hBV hBG hm_d hm2 hε).const_mul η
        have hcomp_t := (compression_power_limit hd hΩ hΩ_per hBV hBG hm_d hm2).const_mul η
        exact (hsum_t.sub hcorr_t).sub hcomp_t
      have hlim_ereal : Filter.liminf (fun h : ℝ => (lowerRHS h : EReal)) (𝓝[>] (0 : ℝ)) =
          (((∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
                ∫ s in Set.Ioi (0 : ℝ),
                  (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s)))) -
            η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace hd0 s)) -
            η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace hd0 s)) : ℝ) : EReal) :=
        (EReal.tendsto_coe.mpr hlim_lower).liminf_eq
      rw [← hlim_ereal]
      refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact hpw h hh
    -- Step C: Send ε → 0⁺ using `power_outer_limit`
    have hε_tend : Tendsto
        (fun ε : ℝ =>
          (∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
              ∫ s in Set.Ioi (0 : ℝ),
                (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s)))) -
          η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace hd0 s)) -
          η * (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace hd0 s)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑ j ∈ Finset.range (K + 1), c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j))) -
          η * ((perReal Ω / 4) * Bm + perReal Ω * A0m) -
          η * (perReal Ω * A0m))) := by
      have hsum_eps : Tendsto
          (fun ε : ℝ => ∑ j ∈ Finset.range (K + 1), c j * (perReal Ω *
            ∫ s in Set.Ioi (0 : ℝ),
              (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑ j ∈ Finset.range (K + 1), c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j)))) := by
        have : ∀ s : Finset ℕ, Tendsto
            (fun ε : ℝ => ∑ j ∈ s, c j * (perReal Ω *
              ∫ s in Set.Ioi (0 : ℝ),
                (-hBG.a0 (m + j) (halfSpace hd0 s) + hBG.aCorr (m + j) ε (halfSpace hd0 s))))
            (𝓝[>] (0 : ℝ))
            (𝓝 (∑ j ∈ s, c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j)))) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t _ ih =>
            simp only [Finset.sum_cons]
            exact ((power_outer_limit hd hΩ hBG (by omega) (by omega)).const_mul (c a)).add ih
        exact this _
      have hcorr_eps : Tendsto
          (fun ε : ℝ => perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace hd0 s))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((perReal Ω / 4) * Bm + perReal Ω * A0m)) := by
        have h1 := (power_outer_limit hd hΩ hBG hm_d hm2).add (tendsto_const_nhds (x := perReal Ω * A0m))
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hint0 := integrableOn_halfSpace_of_localMajorant hd0
          (hBG.a0_cont m hm_d hm2) (hBG.a0_maj m hm_d hm2)
        have hintC := integrableOn_halfSpace_of_localMajorant hd0
          (hBG.aCorr_cont m hm_d hm2 ε hε) (hBG.aCorr_maj m hm_d hm2 ε hε)
        rw [show (fun s : ℝ => -hBG.a0 m (halfSpace hd0 s) + hBG.aCorr m ε (halfSpace hd0 s)) =
              fun s => hBG.aCorr m ε (halfSpace hd0 s) - hBG.a0 m (halfSpace hd0 s) by funext s; ring,
          integral_sub hintC hint0]
        dsimp only [A0m]
        ring
      exact (hsum_eps.sub (hcorr_eps.const_mul η)).sub tendsto_const_nhds
    have hlim_eps_le :
        (((∑ j ∈ Finset.range (K + 1), c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j))) -
          η * ((perReal Ω / 4) * Bm + perReal Ω * A0m) -
          η * (perReal Ω * A0m) : ℝ) : EReal) ≤
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
      refine le_of_tendsto (EReal.tendsto_coe.mpr hε_tend) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hε_liminf ε hε
    -- Step D: Bound the tangential integral of `p₀` from below by `q - η (1 + ‖p‖²)^{-m}`
    have htang_ge :
        (perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) * ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) -
          η * ((perReal Ω / 4) * Bm) ≤
        ∑ j ∈ Finset.range (K + 1), c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j)) := by
      have hint_pow : ∀ k : ℕ, d - 1 < 2 * k →
          Integrable (fun p : Euc (d - 1) => (1 + ‖p‖ ^ 2) ^ (-(k : ℝ))) :=
        fun k hk => integrable_one_add_norm_sq_rpow_neg hd1 hk
      have hint_q : Integrable (fun p : Euc (d - 1) => q (‖p‖ ^ 2)) := integrable_testQ_norm_sq hq
      have hsum_int : (∑ j ∈ Finset.range (K + 1), c j * ((perReal Ω / 4) * resolventBoundaryConst d (m + j))) =
          (perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
            ∫ p : Euc (d - 1), p0 ((1 + ‖p‖ ^ 2)⁻¹)) := by
        have hrew : (fun p : Euc (d - 1) => p0 ((1 + ‖p‖ ^ 2)⁻¹)) =
            fun p => ∑ j ∈ Finset.range (K + 1), c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
          ext p; simp only [p0, highDegPoly]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
        have hint_sum_eq : ∀ s : Finset ℕ,
            (∫ p : Euc (d - 1), ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) =
            ∑ j ∈ s, c j * ∫ p : Euc (d - 1), (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s has ih =>
            simp only [Finset.sum_cons]
            have hs_int : Integrable (fun p : Euc (d - 1) => ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) := by
              clear ih has
              induction s using Finset.cons_induction with
              | empty => simp
              | cons b t _ ih2 =>
                simp only [Finset.sum_cons]
                exact ((hint_pow (m + b) (by omega)).const_mul (c b)).add ih2
            rw [integral_add ((hint_pow (m + a) (by omega)).const_mul (c a)) hs_int,
              integral_const_mul, ih]
        rw [hrew, hint_sum_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold resolventBoundaryConst; ring
      rw [hsum_int]
      have hint_p0 : Integrable (fun p : Euc (d - 1) => p0 ((1 + ‖p‖ ^ 2)⁻¹)) := by
        have hrew : (fun p : Euc (d - 1) => p0 ((1 + ‖p‖ ^ 2)⁻¹)) =
            fun p => ∑ j ∈ Finset.range (K + 1), c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ)) := by
          ext p; simp only [p0, highDegPoly]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
        rw [hrew]
        have : ∀ s : Finset ℕ, Integrable (fun p : Euc (d - 1) => ∑ j ∈ s, c j * (1 + ‖p‖ ^ 2) ^ (-((m + j : ℕ) : ℝ))) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            simp only [Finset.sum_cons]
            exact ((hint_pow (m + a) (by omega)).const_mul (c a)).add ih
        exact this _
      have hmono_int : (∫ p : Euc (d - 1), (q (‖p‖ ^ 2) - η * (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)))) ≤
          ∫ p : Euc (d - 1), p0 ((1 + ‖p‖ ^ 2)⁻¹) := by
        refine integral_mono (hint_q.sub ((hint_pow m (by omega)).const_mul η)) hint_p0 fun p => ?_
        have ht : (1 + ‖p‖ ^ 2)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖p‖])⟩
        have hb := (abs_le.mp (hg0 _ ht)).2
        dsimp only [g] at hb
        have hpow_m : ((1 + ‖p‖ ^ 2)⁻¹) ^ m = (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast (1 + ‖p‖ ^ 2) m, ← Real.rpow_neg (by positivity)]
        rw [testTransform_inv_one_add _ (sq_nonneg ‖p‖), hpow_m] at hb
        linarith
      rw [integral_sub hint_q ((hint_pow m (by omega)).const_mul η), integral_const_mul] at hmono_int
      have hcoeff_nn : 0 ≤ (perReal Ω / 4) * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) := by
        have hp : 0 ≤ perReal Ω := ENNReal.toReal_nonneg
        positivity
      have hmul := mul_le_mul_of_nonneg_left hmono_int hcoeff_nn
      rw [mul_assoc, mul_assoc] at hmul
      refine le_trans ?_ hmul
      unfold Bm resolventBoundaryConst
      linarith
    refine le_trans ?_ hlim_eps_le
    rw [EReal.coe_le_coe_iff]
    linarith
  -- Step E: Send η → 0⁺!
  have hlim_eta : Tendsto
      (fun η : ℝ =>
        (((perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
            ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) -
          η * (perReal Ω * ((1 / 2 : ℝ) * Bm + 2 * A0m)) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
          ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have h1 : Tendsto (fun η : ℝ => η * (perReal Ω * ((1 / 2 : ℝ) * Bm + 2 * A0m)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const (perReal Ω * ((1 / 2 : ℝ) * Bm + 2 * A0m))
    simpa using tendsto_const_nhds.sub h1
  refine le_of_tendsto hlim_eta ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact hη_bound η hη

end NeumannPerim
