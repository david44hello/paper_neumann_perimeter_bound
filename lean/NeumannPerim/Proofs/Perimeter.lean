-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Perimeter Translation Estimate, Scaling, Heat-Loss Bound, and Concrete Witness

All theorems in this file are proved directly from Mathlib with zero external hypotheses:
1. Volume and De Giorgi perimeter scaling under dilation `dilateSet r U`.
2. BV translation estimate `|(U △ (U + z))| ≤ 2 ‖z‖ Per(U)`.
3. Gaussian heat-loss bound `H_r(U) ≤ C_d r Per(U)` (for eq. (5.1) of the paper).
4. Concrete non-vacuous witness: the open unit cube `(0, 1)^d` has `IsFiniteVolOpen`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Pointwise

namespace NeumannPerim

/-! ## 1. Volume and integral scaling under dilation -/

theorem dilateSet_eq_preimage {d : ℕ} (r : ℝ) (U : Set (Euc d)) :
    dilateSet r U = (fun x : Euc d => r⁻¹ • x) ⁻¹' U := rfl

theorem isOpen_dilateSet {d : ℕ} {r : ℝ} {U : Set (Euc d)} (hU : IsOpen U) :
    IsOpen (dilateSet r U) :=
  hU.preimage (continuous_const_smul r⁻¹)

theorem dilateSet_eq_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0) (U : Set (Euc d)) :
    dilateSet r U = (fun x : Euc d => r • x) '' U := by
  ext x
  simp only [dilateSet, mem_ofPred_eq, mem_image]
  exact ⟨fun hx => ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr x⟩,
    fun ⟨y, hy, h⟩ => by subst h; rwa [inv_smul_smul₀ hr]⟩

theorem volume_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) :
    volume (dilateSet r U) = ENNReal.ofReal (r ^ d) * volume U := by
  have hsmul : dilateSet r U = r • U := by
    rw [dilateSet_eq_smul hr.ne']; rfl
  rw [hsmul, Measure.addHaar_smul]
  simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]

theorem vol_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) :
    vol (dilateSet r U) = r ^ d * vol U := by
  unfold vol
  rw [volume_dilateSet hr U, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

theorem isFiniteVolOpen_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) : IsFiniteVolOpen (dilateSet r U) := by
  refine ⟨isOpen_dilateSet hU.1, ?_, ?_⟩
  · rw [volume_dilateSet hr U]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne' hU.2.1.ne'
  · rw [volume_dilateSet hr U]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.2.2

theorem integral_comp_smul_euc {d : ℕ} {r : ℝ} (hr : 0 < r) (f : Euc d → ℝ) :
    (∫ x : Euc d, f (r • x)) = r ^ (-(d : ℤ)) * ∫ y : Euc d, f y := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Euc d))) f r
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [h, abs_of_pos (inv_pos.mpr (pow_pos hr d)), zpow_neg, zpow_natCast]

theorem setIntegral_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (Ω : Set (Euc d)) (ψ : Euc d → ℝ) :
    (∫ x in dilateSet r Ω, ψ (r⁻¹ • x)) = r ^ d * ∫ y in Ω, ψ y := by
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r hr.ne'
  have hme : MeasurableEmbedding e := e.measurableEmbedding
  have hmap : Measure.map e (volume.restrict Ω) =
      ENNReal.ofReal (r⁻¹ ^ d) • volume.restrict (dilateSet r Ω) := by
    ext s hs
    rw [Measure.map_apply hme.measurable hs, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hme.measurable hs), Measure.restrict_apply hs]
    have hpre : (e ⁻¹' s) ∩ Ω =
        (fun x : Euc d => r⁻¹ • x) '' (s ∩ dilateSet r Ω) := by
      ext y
      simp only [e, Homeomorph.smulOfNeZero_apply, mem_inter_iff, mem_preimage, mem_image,
        dilateSet, mem_ofPred_eq]
      constructor
      · intro ⟨hys, hyΩ⟩
        exact ⟨r • y, ⟨hys, by rwa [inv_smul_smul₀ hr.ne']⟩, inv_smul_smul₀ hr.ne' y⟩
      · rintro ⟨x, ⟨hxs, hxΩ⟩, rfl⟩
        exact ⟨by rwa [smul_inv_smul₀ hr.ne'], hxΩ⟩
    rw [hpre]
    have hsmul_set : (fun x : Euc d => r⁻¹ • x) '' (s ∩ dilateSet r Ω) = r⁻¹ • (s ∩ dilateSet r Ω) := rfl
    rw [hsmul_set, Measure.addHaar_smul]
    simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos (inv_pos.mpr hr) d)]
  have hint := hme.integral_map (μ := volume.restrict Ω) (g := fun x : Euc d => ψ (r⁻¹ • x))
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hr.le) d),
    smul_eq_mul] at hint
  have hsimp : (∫ y in Ω, ψ (r⁻¹ • e y)) = ∫ y in Ω, ψ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e, Homeomorph.smulOfNeZero_apply, inv_smul_smul₀ hr.ne']
  rw [hsimp] at hint
  have hrpow : r ^ d * r⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  calc ∫ x in dilateSet r Ω, ψ (r⁻¹ • x)
      = r ^ d * (r⁻¹ ^ d * ∫ x in dilateSet r Ω, ψ (r⁻¹ • x)) := by
        rw [← mul_assoc, hrpow, one_mul]
    _ = r ^ d * ∫ y in Ω, ψ y := by rw [hint]

/-! ## 2. De Giorgi perimeter scaling under dilation -/

private theorem divField_comp_smul {d : ℕ} {r : ℝ} (_hr : r ≠ 0)
    {φ : Euc d → Euc d} (hφ : ContDiff ℝ 1 φ) (x : Euc d) :
    divField (fun y => φ (r⁻¹ • y)) x = r⁻¹ * divField φ (r⁻¹ • x) := by
  unfold divField
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : HasFDerivAt (fun y : Euc d => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).const_smul r⁻¹
  have h2 : HasFDerivAt φ (fderiv ℝ φ (r⁻¹ • x)) (r⁻¹ • x) :=
    (hφ.differentiable one_ne_zero (r⁻¹ • x)).hasFDerivAt
  have hcomp := (h2.comp x h1).fderiv
  change (fderiv ℝ (φ ∘ fun y => r⁻¹ • y) x (EuclideanSpace.single i 1)) i = _
  rw [hcomp]
  simp

theorem perimeter_dilateSet {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (Ω : Set (Euc d)) :
    perimeter (dilateSet r Ω) = ENNReal.ofReal (r ^ (d - 1)) * perimeter Ω := by
  have hpow : r ^ d * r⁻¹ = r ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hr.ne']
  apply le_antisymm
  · refine iSup₂_le fun φ hφ => ?_
    let ψ : Euc d → Euc d := fun y => φ (r • y)
    have hψ_cd : ContDiff ℝ 1 ψ := hφ.1.comp (contDiff_id.const_smul r)
    have hψ_supp : HasCompactSupport ψ :=
      hφ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
    have hψ_bd : ∀ y, ‖ψ y‖ ≤ 1 := fun y => hφ.2.2 (r • y)
    have hdiv : ∀ x, divField φ x = r⁻¹ * divField ψ (r⁻¹ • x) := by
      intro x
      have h1 : (fun y => ψ (r⁻¹ • y)) = φ := by
        ext y; simp [ψ, smul_inv_smul₀ hr.ne']
      have h2 := divField_comp_smul hr.ne' hψ_cd x
      rw [h1] at h2
      exact h2
    calc ENNReal.ofReal (∫ x in dilateSet r Ω, divField φ x)
        = ENNReal.ofReal (∫ x in dilateSet r Ω, r⁻¹ * divField ψ (r⁻¹ • x)) := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hdiv)
      _ = ENNReal.ofReal (r ^ (d - 1) * ∫ y in Ω, divField ψ y) := by
          rw [integral_const_mul, setIntegral_dilateSet hr Ω (divField ψ), ← mul_assoc,
            mul_comm r⁻¹ (r ^ d), hpow]
      _ = ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (∫ y in Ω, divField ψ y) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      _ ≤ ENNReal.ofReal (r ^ (d - 1)) * perimeter Ω := by
          gcongr
          exact le_iSup₂_of_le ψ ⟨hψ_cd, hψ_supp, hψ_bd⟩ le_rfl
  · rw [perimeter, ENNReal.mul_iSup]
    refine iSup_le fun ψ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hψ => ?_
    let φ : Euc d → Euc d := fun x => ψ (r⁻¹ • x)
    have hφ_cd : ContDiff ℝ 1 φ := hψ.1.comp (contDiff_id.const_smul r⁻¹)
    have hφ_supp : HasCompactSupport φ :=
      hψ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have hφ_bd : ∀ x, ‖φ x‖ ≤ 1 := fun x => hψ.2.2 (r⁻¹ • x)
    calc ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (∫ y in Ω, divField ψ y)
        = ENNReal.ofReal (r ^ (d - 1) * ∫ y in Ω, divField ψ y) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      _ = ENNReal.ofReal (∫ x in dilateSet r Ω, divField φ x) := by
          congr 1
          have : (∫ x in dilateSet r Ω, divField φ x) =
              ∫ x in dilateSet r Ω, r⁻¹ * divField ψ (r⁻¹ • x) :=
            integral_congr_ae (Eventually.of_forall fun x => divField_comp_smul hr.ne' hψ.1 x)
          rw [this, integral_const_mul, setIntegral_dilateSet hr Ω (divField ψ), ← mul_assoc,
            mul_comm r⁻¹ (r ^ d), hpow]
      _ ≤ perimeter (dilateSet r Ω) :=
          le_iSup₂_of_le φ ⟨hφ_cd, hφ_supp, hφ_bd⟩ le_rfl

/-! ## 3. BV translation estimate `|Ω △ (Ω + z)| ≤ 2 ‖z‖ Per(Ω)` -/

private lemma divergence_scalar_direction {d : ℕ} {ψ : Euc d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (u x : Euc d) :
    divField (fun y => ψ y • u) x = fderiv ℝ ψ x u := by
  have hu : ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) = u := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u
  calc
    divField (fun y => ψ y • u) x
        = ∑ i : Fin d, u i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      unfold divField
      rw [fderiv_smul_const (hψ.differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    _ = fderiv ℝ ψ x u := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ ψ x) hu

private lemma integral_direction_le_perimeter {d : ℕ} {Ω : Set (Euc d)}
    (hP : perimeter Ω ≠ ⊤) {ψ : Euc d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1)
    (v : Euc d) :
    (∫ x in Ω, fderiv ℝ ψ x v) ≤ ‖v‖ * perReal Ω := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'.le), inv_mul_cancel₀ hv'.ne']
  have hc' : HasCompactSupport (fun x => ψ x • u) := hc.smul_right (f' := fun _ => u)
  have hb' (x : Euc d) : ‖ψ x • u‖ ≤ 1 := by
    rw [norm_smul, hu, mul_one]
    exact hb x
  have h : (∫ x in Ω, fderiv ℝ ψ x u) ≤ perReal Ω := by
    unfold perReal
    rw [← ENNReal.ofReal_le_iff_le_toReal hP]
    simp_rw [← divergence_scalar_direction hψ u]
    exact le_iSup₂_of_le (fun x => ψ x • u) ⟨hψ.smul contDiff_const, hc', hb'⟩ le_rfl
  apply (inv_mul_le_iff₀ hv').mp
  simpa only [u, map_smul, smul_eq_mul, integral_const_mul] using h

private lemma integral_translation_perimeter {d : ℕ} {Ω : Set (Euc d)}
    (hV : volume Ω ≠ ⊤) (hP : perimeter Ω ≠ ⊤) {ψ : Euc d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1)
    (v : Euc d) :
    |(∫ x in Ω, ψ (x + v)) - ∫ x in Ω, ψ x| ≤ ‖v‖ * perReal Ω := by
  let F := fun t : ℝ => ∫ x in Ω, ψ (x + t • v)
  let G := fun t : ℝ => ∫ x in Ω, fderiv ℝ ψ (x + t • v) v
  have hD : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (hc.fderiv_apply ℝ v).exists_bound_of_continuous hD
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have hcont (s : ℝ) : Continuous (fun x => ψ (x + s • v)) :=
      hψ.continuous.comp (continuous_id.add continuous_const)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Ω) (x₀ := t) (s := univ) (bound := fun _ => M)
      (F := fun s x => ψ (x + s • v)) (F' := fun s x => fderiv ℝ ψ (x + s • v) v)
      univ_mem (.of_forall fun s => (hcont s).aestronglyMeasurable)
      (IntegrableOn.of_bound hV.lt_top (hcont t).aestronglyMeasurable 1
        (.of_forall fun x => hb _))
      ((hD.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (.of_forall fun x s _ => hM (x + s • v)) (integrableOn_const hV)
      (.of_forall fun x s _ => ?_)).2
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
    exact (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hFc.continuousOn
    (fun s _ => hF s)
  have hsub : (∫ x in Ω, ψ (x + v)) - ∫ x in Ω, ψ x = G t := by
    simpa [F] using ht.symm
  rw [hsub]
  let ψt : Euc d → ℝ := fun x => ψ (x + t • v)
  have hψt : ContDiff ℝ 1 ψt := hψ.comp (contDiff_id.add contDiff_const)
  have hct : HasCompactSupport ψt := hc.comp_homeomorph (Homeomorph.addRight (t • v))
  have hbt : ∀ x, ‖ψt x‖ ≤ 1 := fun x => hb (x + t • v)
  have hfd : ∀ w x, fderiv ℝ ψt x w = fderiv ℝ ψ (x + t • v) w := by
    intro w x
    have h1 : HasFDerivAt (fun y : Euc d => y + t • v) (ContinuousLinearMap.id ℝ (Euc d)) x :=
      (hasFDerivAt_id x).add_const (t • v)
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x + t • v)) (x + t • v) :=
      (hψ.differentiable one_ne_zero _).hasFDerivAt
    change (fderiv ℝ (ψ ∘ fun y => y + t • v) x) w = _
    rw [(h2.comp x h1).fderiv]
    simp
  rw [abs_le]
  constructor
  · have hneg := integral_direction_le_perimeter hP hψt hct hbt (-v)
    simp only [norm_neg, hfd, map_neg, integral_neg] at hneg
    linarith
  · have hpos := integral_direction_le_perimeter hP hψt hct hbt v
    simp only [hfd] at hpos
    exact hpos

/-- Smooth cutoff `ψ ∈ C^1_c` equal to `1` on compact `K` and `0` on `L + v` when `K` and `L + v`
are disjoint, built from finite `ContDiffBump` functions via `1 - ∏ (1 - b_i)`. -/
private lemma shift_cutoff {d : ℕ} {K L : Set (Euc d)} (hK : IsCompact K) (hL : IsCompact L)
    (v : Euc d) (hsep : K ⊆ ((fun x => x - v) ⁻¹' L)ᶜ) :
    ∃ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, ψ x = 1) ∧ (∀ x ∈ L, ψ (x + v) = 0) := by
  have hclosed : IsClosed ((fun x : Euc d => x - v) ⁻¹' L) :=
    hL.isClosed.preimage (continuous_id.sub continuous_const)
  have hopen : IsOpen ((fun x : Euc d => x - v) ⁻¹' L)ᶜ := hclosed.isOpen_compl
  have hcov : ∀ x ∈ K, ∃ b : ContDiffBump x, Metric.closedBall x b.rOut ⊆ ((fun y => y - v) ⁻¹' L)ᶜ := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x (hsep hx)
    refine ⟨⟨r / 3, r / 2, by positivity, by linarith⟩, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  choose b hb using fun x : K => hcov x.1 x.2
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (b x).rIn := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (b x).rIn)
    (fun _ => Metric.isOpen_ball) hopen_cov
  let ψ : Euc d → ℝ := fun y => 1 - ∏ x ∈ s, (1 - (b x) y)
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have hprod_cd : ∀ u : Finset K, ContDiff ℝ 1 (fun y : Euc d => ∏ x ∈ u, (1 - (b x) y)) := by
      intro u
      induction u using Finset.cons_induction with
      | empty => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Euc d => (1 : ℝ)))
      | cons a t _ ih =>
        simp only [Finset.prod_cons]
        exact (contDiff_const.sub ((b a).contDiff (n := 1))).mul ih
    exact contDiff_const.sub (hprod_cd s)
  have hψ_range : ∀ y, ψ y ∈ Icc (0 : ℝ) 1 := by
    intro y
    have hprod_ge : 0 ≤ ∏ x ∈ s, (1 - (b x) y) :=
      Finset.prod_nonneg fun x _ => sub_nonneg.mpr (b x).le_one
    have hprod_le : ∏ x ∈ s, (1 - (b x) y) ≤ 1 := by
      have hle_u : ∀ u : Finset K, ∏ x ∈ u, (1 - (b x) y) ≤ 1 := by
        intro u
        induction u using Finset.cons_induction with
        | empty => simp
        | cons a t _ ih =>
          rw [Finset.prod_cons]
          have h1 : 1 - (b a) y ≤ 1 := sub_le_self 1 (b a).nonneg
          have h2 : 0 ≤ ∏ x ∈ t, (1 - (b x) y) :=
            Finset.prod_nonneg fun x _ => sub_nonneg.mpr (b x).le_one
          nlinarith
      exact hle_u s
    exact ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.intro
      (s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (b x).rOut) ?_
    intro y hy
    have hall : ∀ x ∈ s, (b x) y = 0 := by
      intro x hx
      apply (b x).zero_of_le_dist
      by_contra hlt
      push Not at hlt
      exact hy (mem_biUnion hx (Metric.mem_closedBall.mpr hlt.le))
    have hprod1 : ∏ x ∈ s, (1 - (b x) y) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [hall x hx, sub_zero]
    simp [ψ, hprod1]
  have hψ_one : ∀ y ∈ K, ψ y = 1 := by
    intro y hy
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hs hy)
    have hbx : (b x) y = 1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy)
    have hprod0 : ∏ z ∈ s, (1 - (b z) y) = 0 :=
      Finset.prod_eq_zero hxs (by rw [hbx, sub_self])
    simp [ψ, hprod0]
  have hψ_zero : ∀ y ∈ L, ψ (y + v) = 0 := by
    intro y hy
    have hall : ∀ x ∈ s, (b x) (y + v) = 0 := by
      intro x _
      apply (b x).zero_of_le_dist
      by_contra hlt
      push Not at hlt
      have hmem : y + v ∈ Metric.closedBall x.1 (b x).rOut := Metric.mem_closedBall.mpr hlt.le
      exact hb x hmem (by change y + v - v ∈ L; rwa [add_sub_cancel_right])
    have hprod1 : ∏ x ∈ s, (1 - (b x) (y + v)) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [hall x hx, sub_zero]
    simp [ψ, hprod1]
  exact ⟨ψ, hψ_cd, hψ_supp, hψ_range, hψ_one, hψ_zero⟩

private lemma compact_translation_estimate {d : ℕ} {Ω : Set (Euc d)}
    (hV : volume Ω ≠ ⊤) (hP : perimeter Ω ≠ ⊤) (v : Euc d) {K L : Set (Euc d)}
    (hK : IsCompact K) (hKO : K ⊆ Ω \ ((fun x => x - v) ⁻¹' Ω))
    (hL : IsCompact L) (hLO : L ⊆ Ω) :
    volume.real K ≤ ‖v‖ * perReal Ω + volume.real (Ω \ L) := by
  have hsep : K ⊆ ((fun x => x - v) ⁻¹' L)ᶜ := by
    intro x hx hxL
    exact (hKO hx).2 (hLO hxL)
  obtain ⟨ψ, hψ, hc, hrange, hone, hzero⟩ := shift_cutoff hK hL v hsep
  have hb (x : Euc d) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hi : IntegrableOn ψ Ω := (hψ.continuous.integrable_of_hasCompactSupport hc).integrableOn
  have hi' : IntegrableOn (fun x => ψ (x + v)) Ω :=
    IntegrableOn.of_bound hV.lt_top
      (hψ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable 1
      (.of_forall fun x => hb _)
  have hz : (∫ x in L, ψ (x + v)) = 0 := setIntegral_eq_zero_of_forall_eq_zero hzero
  have hrem : (∫ x in Ω, ψ (x + v)) ≤ volume.real (Ω \ L) := by
    calc
      ∫ x in Ω, ψ (x + v) = ∫ x in Ω \ L, ψ (x + v) := by
        rw [setIntegral_sdiff hL.measurableSet hi' hLO, hz, sub_zero]
      _ ≤ ∫ _ in Ω \ L, (1 : ℝ) :=
        integral_mono (hi'.mono_set sdiff_subset) ((integrableOn_const hV).mono_set sdiff_subset)
          (fun x => (hrange _).2)
      _ = volume.real (Ω \ L) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  calc
    volume.real K = ∫ _ in K, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in K, ψ x := setIntegral_congr_fun hK.measurableSet fun x hx => (hone x hx).symm
    _ ≤ ∫ x in Ω, ψ x := setIntegral_mono_set hi (.of_forall fun x => (hrange x).1)
      (.of_forall fun _ hx => (hKO hx).1)
    _ ≤ ‖v‖ * perReal Ω + ∫ x in Ω, ψ (x + v) := by
      apply sub_le_iff_le_add.mp
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact integral_translation_perimeter hV hP hψ hc hb v
    _ ≤ ‖v‖ * perReal Ω + volume.real (Ω \ L) := add_le_add le_rfl hrem

/-- One-sided translation volume bound `|Ω \ (Ω + v)| ≤ ‖v‖ Per(Ω)`. -/
theorem translation_sdiff_le_perimeter {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    (hV : volume Ω ≠ ⊤) (hP : perimeter Ω ≠ ⊤) (v : Euc d) :
    volume.real (Ω \ ((fun x => x - v) ⁻¹' Ω)) ≤ ‖v‖ * perReal Ω := by
  have hT : MeasurableSet ((fun x : Euc d => x - v) ⁻¹' Ω) := (measurable_id.sub_const v) hΩ
  have hD : volume (Ω \ ((fun x => x - v) ⁻¹' Ω)) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono sdiff_subset)
  let B := ‖v‖ * perReal Ω
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  by_contra! h
  obtain ⟨K, hKO, hK, hlarge⟩ := (hΩ.diff hT).exists_lt_isCompact_of_ne_top hD
    ((ENNReal.ofReal_lt_iff_lt_toReal hB hD).mpr h)
  have hgap : 0 < volume.real K - B :=
    sub_pos.mpr ((ENNReal.ofReal_lt_iff_lt_toReal hB hK.measure_lt_top.ne).mp hlarge)
  obtain ⟨L, hLO, hL, hsmall⟩ := hΩ.exists_isCompact_sdiff_lt hV (ENNReal.ofReal_pos.mpr hgap).ne'
  have hrem : volume.real (Ω \ L) < volume.real K - B := ENNReal.toReal_lt_of_lt_ofReal hsmall
  exact (not_lt_of_ge (compact_translation_estimate hV hP v hK hKO hL hLO))
    (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hrem)

/-- Symmetric-difference translation bound `|Ω △ (Ω - z)| ≤ 2 ‖z‖ Per(Ω)`. -/
theorem volume_symmDiff_translate_le {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    (hV : volume Ω ≠ ⊤) (hP : perimeter Ω ≠ ⊤) (z : Euc d) :
    (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal ≤ 2 * ‖z‖ * perReal Ω := by
  have h1 : Ω \ ((fun x => x + z) ⁻¹' Ω) = Ω \ ((fun x => x - (-z)) ⁻¹' Ω) := by
    ext x; simp [sub_neg_eq_add]
  have h2 : volume (((fun x => x + z) ⁻¹' Ω) \ Ω) = volume (Ω \ ((fun x => x - z) ⁻¹' Ω)) := by
    have hpre : ((fun x => x + z) ⁻¹' Ω) \ Ω = (fun y => y + z) ⁻¹' (Ω \ ((fun x => x - z) ⁻¹' Ω)) := by
      ext x; simp [add_sub_cancel_right]
    rw [hpre, measure_preimage_add_right]
  have hfin1 : volume (Ω \ ((fun x => x + z) ⁻¹' Ω)) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono sdiff_subset)
  have hfin2 : volume (((fun x => x + z) ⁻¹' Ω) \ Ω) ≠ ⊤ := by
    rw [h2]; exact ne_top_of_le_ne_top hV (measure_mono sdiff_subset)
  have hle : volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω)) ≤
      volume (Ω \ ((fun x => x + z) ⁻¹' Ω)) + volume (((fun x => x + z) ⁻¹' Ω) \ Ω) :=
    measure_union_le _ _
  have htoReal : (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal ≤
      (volume (Ω \ ((fun x => x + z) ⁻¹' Ω))).toReal +
      (volume (((fun x => x + z) ⁻¹' Ω) \ Ω)).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
  have hb1 : (volume (Ω \ ((fun x => x + z) ⁻¹' Ω))).toReal ≤ ‖z‖ * perReal Ω := by
    rw [h1]; simpa [norm_neg, Measure.real] using translation_sdiff_le_perimeter hΩ hV hP (-z)
  have hb2 : (volume (((fun x => x + z) ⁻¹' Ω) \ Ω)).toReal ≤ ‖z‖ * perReal Ω := by
    rw [h2]; simpa [Measure.real] using translation_sdiff_le_perimeter hΩ hV hP z
  linarith

/-! ## 4. Gaussian heat-loss bound `H_r(Ω) ≤ C_d r Per(Ω)` -/

/-- Explicit Gaussian first-moment constant `∫_{ℝ^d} (4π)^{-d/2} e^{-|u|²/4} |u| du`. -/
def heatMomentConst (d : ℕ) : ℝ :=
  ∫ u : Euc d, heatKernel d 1 u * ‖u‖

theorem heatMomentConst_nonneg (d : ℕ) : 0 ≤ heatMomentConst d := by
  refine integral_nonneg fun u => mul_nonneg ?_ (norm_nonneg u)
  unfold heatKernel
  positivity

/-- Integrability of `z ↦ G_{r²}(z) ‖z‖` on `ℝ^d` for `r > 0`. -/
theorem integrable_heatKernel_mul_norm {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : Euc d => heatKernel d (r ^ 2) z * ‖z‖) := by
  have hb : (0 : ℝ) < (4 * r ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hcoord : ∀ j : Fin d,
      Integrable (fun f : Fin d → ℝ => |f j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2)))
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    intro j
    have heq : (fun f : Fin d → ℝ => |f j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))) =
        fun f => ∏ i : Fin d, (if i = j then |f i| * Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))
          else Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))) := by
      ext f
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => if i = j then |f i| * Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))
          else Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2))) (Finset.mem_univ j)]
      simp only [ite_true]
      rw [mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [heq]
    refine Integrable.fintype_prod (f := fun i (x : ℝ) =>
      if i = j then |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))
      else Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2)))
      (μ := fun _ : Fin d => (volume : Measure ℝ)) fun i => ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hpos : Integrable (fun x : ℝ => |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) := by
        have h1 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) (Set.Ioi 0) := by
          simpa [neg_mul] using (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 1)).integrableOn
        have h2 : IntegrableOn (fun x : ℝ => x * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) (Set.Ioi 0) :=
          h1.congr_fun (fun x _ => by simp) measurableSet_Ioi
        have heven : ∀ x : ℝ, |(-x)| * Real.exp (-((4 * r ^ 2)⁻¹ * (-x) ^ 2)) =
            |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2)) := fun x => by simp
        have hIoi : IntegrableOn (fun x : ℝ => |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) (Set.Ioi 0) :=
          h2.congr_fun (fun x hx => by simp [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
        have hIic : IntegrableOn (fun x : ℝ => |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) (Set.Iic 0) := by
          have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding
            (f := fun x : ℝ => |x| * Real.exp (-((4 * r ^ 2)⁻¹ * x ^ 2))) (s := Set.Iic 0)
          have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
          rw [hpre] at h1
          exact h1.mp ((hIoi.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun (fun x _ => (heven x).symm) measurableSet_Ici)
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hIic.union hIoi
      exact hpos
    · simp only [hij, ite_false]
      simpa [neg_mul] using integrable_exp_neg_mul_sq hb
  have hsum : Integrable (fun f : Fin d → ℝ =>
      ∑ j : Fin d, |f j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2)))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    have : ∀ s : Finset (Fin d), Integrable (fun f : Fin d → ℝ =>
        ∑ j ∈ s, |f j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2)))
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact (hcoord a).add ih
    exact this Finset.univ
  have hdom : Integrable (fun z : Euc d =>
      (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) *
        ∑ j : Fin d, |z j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (z i) ^ 2))) := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hcomp := (hmp.integrable_comp_emb
      (g := fun f : Fin d → ℝ => ∑ j : Fin d, |f j| * ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (f i) ^ 2)))
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hsum
    exact hcomp.const_mul _
  have hcont_fn : Continuous (fun z : Euc d => heatKernel d (r ^ 2) z * ‖z‖) := by
    unfold heatKernel
    exact (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))).mul continuous_norm
  refine hdom.mono' hcont_fn.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hk_nn : 0 ≤ heatKernel d (r ^ 2) z := by unfold heatKernel; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hk_nn (norm_nonneg z))]
  unfold heatKernel
  have hexp : Real.exp (-(‖z‖ ^ 2) / (4 * r ^ 2)) =
      ∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (z i) ^ 2)) := by
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    rw [neg_div, div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hexp, mul_assoc, ← Finset.sum_mul, mul_comm (∏ i : Fin d, Real.exp (-((4 * r ^ 2)⁻¹ * (z i) ^ 2))) ‖z‖]
  gcongr
  calc ‖z‖ = Real.sqrt (∑ j : Fin d, |z j| ^ 2) := by
        rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt ((∑ j : Fin d, |z j|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
    _ = ∑ j : Fin d, |z j| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Scaling of the Gaussian first moment: `∫ G_{r²}(z) ‖z‖ dz = r * heatMomentConst d`. -/
theorem integral_heatKernel_mul_norm {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ z : Euc d, heatKernel d (r ^ 2) z * ‖z‖) = r * heatMomentConst d := by
  unfold heatMomentConst
  have h1 : (∫ z : Euc d, heatKernel d (r ^ 2) z * ‖z‖) =
      r ^ d * ∫ u : Euc d, heatKernel d (r ^ 2) (r • u) * ‖r • u‖ := by
    have h := integral_comp_smul_euc hr (fun z : Euc d => heatKernel d (r ^ 2) z * ‖z‖)
    rw [h, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]
  rw [h1, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hexp : -(r * ‖u‖) ^ 2 / (4 * r ^ 2) = -(‖u‖ ^ 2) / (4 * 1) := by
    field_simp [hr.ne']
  rw [hexp]
  have hpow : r ^ d * (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
    rw [mul_one, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (r ^ 2) ^ (-(d : ℝ) / 2) = r ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 1; ring
    rw [h2, ← Real.rpow_natCast r d]
    calc r ^ (d : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)))
        = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ (d : ℝ) * r ^ (-(d : ℝ))) := by ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * 1 := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) := mul_one _
  calc r ^ d * ((4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖u‖ ^ 2) / (4 * 1)) * (r * ‖u‖))
      = r * ((r ^ d * (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2)) *
          Real.exp (-(‖u‖ ^ 2) / (4 * 1)) * ‖u‖) := by ring
    _ = r * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * Real.exp (-(‖u‖ ^ 2) / (4 * 1)) * ‖u‖) := by
        rw [hpow]

/-- Exact heat-loss bound `H_r(Ω) ≤ heatMomentConst d * r * Per(Ω)` (used in eq. (5.1) of the paper). -/
theorem heatLoss_le_mul_perimeter {d : ℕ} {Ω : Set (Euc d)}
    (hΩ : MeasurableSet Ω) (hV : volume Ω ≠ ⊤) (hP : perimeter Ω ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    heatLoss Ω r ≤ heatMomentConst d * r * perReal Ω := by
  unfold heatLoss
  have hint_dom : Integrable (fun z : Euc d => (2 * perReal Ω) * (heatKernel d (r ^ 2) z * ‖z‖)) :=
    (integrable_heatKernel_mul_norm hr).const_mul _
  have hbound : ∀ z : Euc d,
      heatKernel d (r ^ 2) z * (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal ≤
      (2 * perReal Ω) * (heatKernel d (r ^ 2) z * ‖z‖) := by
    intro z
    have hk : 0 ≤ heatKernel d (r ^ 2) z := by unfold heatKernel; positivity
    have htr := volume_symmDiff_translate_le hΩ hV hP z
    calc heatKernel d (r ^ 2) z * (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal
        ≤ heatKernel d (r ^ 2) z * (2 * ‖z‖ * perReal Ω) :=
          mul_le_mul_of_nonneg_left htr hk
      _ = (2 * perReal Ω) * (heatKernel d (r ^ 2) z * ‖z‖) := by ring
  have hmeas_symm : AEStronglyMeasurable
      (fun z : Euc d => heatKernel d (r ^ 2) z *
        (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal) volume := by
    have hhk : Continuous (fun z : Euc d => heatKernel d (r ^ 2) z) := by
      unfold heatKernel; fun_prop
    have hsymm_eq : (fun z : Euc d => (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal) =
        fun z => (∫⁻ x : Euc d, (symmDiff Ω ((fun x => x + z) ⁻¹' Ω)).indicator 1 x).toReal := by
      ext z
      have hmz : MeasurableSet (symmDiff Ω ((fun x : Euc d => x + z) ⁻¹' Ω)) :=
        hΩ.symmDiff (hΩ.preimage (measurable_id.add_const z))
      rw [lintegral_indicator hmz]
      simp
    have hmeas_prod : Measurable (fun p : Euc d × Euc d =>
        (symmDiff Ω ((fun x => x + p.1) ⁻¹' Ω)).indicator (1 : Euc d → ℝ≥0∞) p.2) := by
      have hset : MeasurableSet {p : Euc d × Euc d | p.2 ∈ symmDiff Ω ((fun x => x + p.1) ⁻¹' Ω)} := by
        have hm1 : MeasurableSet {p : Euc d × Euc d | p.2 ∈ Ω} := hΩ.preimage measurable_snd
        have hm2 : MeasurableSet {p : Euc d × Euc d | p.2 + p.1 ∈ Ω} :=
          hΩ.preimage (measurable_snd.add measurable_fst)
        exact (hm1.diff hm2).union (hm2.diff hm1)
      have heq : (fun p : Euc d × Euc d =>
          (symmDiff Ω ((fun x => x + p.1) ⁻¹' Ω)).indicator (1 : Euc d → ℝ≥0∞) p.2) =
          {p : Euc d × Euc d | p.2 ∈ symmDiff Ω ((fun x => x + p.1) ⁻¹' Ω)}.indicator 1 := by
        ext ⟨z, x⟩; by_cases hx : x ∈ symmDiff Ω ((fun y => y + z) ⁻¹' Ω) <;> simp [hx]
      rw [heq]
      exact measurable_const.indicator hset
    have hmeas_vol : Measurable (fun z : Euc d => (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal) := by
      rw [hsymm_eq]
      exact (Measurable.lintegral_prod_right hmeas_prod).ennreal_toReal
    exact (hhk.measurable.mul hmeas_vol).aestronglyMeasurable
  have hint_lhs : Integrable (fun z : Euc d =>
      heatKernel d (r ^ 2) z * (volume (symmDiff Ω ((fun x => x + z) ⁻¹' Ω))).toReal) := by
    refine hint_dom.mono' hmeas_symm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by unfold heatKernel; positivity) ENNReal.toReal_nonneg)]
    exact hbound z
  have hle := integral_mono hint_lhs hint_dom hbound
  rw [integral_const_mul, integral_heatKernel_mul_norm hr] at hle
  linarith

/-! ## 5. Non-vacuous concrete witness: the open unit cube `(0, 1)^d` -/

/-- Open unit cube `(0, 1)^d ⊂ ℝ^d`. -/
def unitCube (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, 0 < x i ∧ x i < 1}

theorem isOpen_unitCube (d : ℕ) : IsOpen (unitCube d) := by
  have heq : unitCube d = ⋂ i : Fin d, {x : Euc d | 0 < x i} ∩ {x : Euc d | x i < 1} := by
    ext x; simp [unitCube]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous (fun x : Euc d => x i) := PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : unitCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, mem_preimage, Set.mem_pi, mem_univ, mem_Ioo, true_implies, mem_ofPred_eq]
    rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1) = 1
  simp [Measure.pi_pi, Real.volume_Ioo]

theorem isFiniteVolOpen_unitCube (d : ℕ) : IsFiniteVolOpen (unitCube d) := by
  refine ⟨isOpen_unitCube d, ?_, ?_⟩ <;> rw [volume_unitCube] <;> simp

end NeumannPerim
