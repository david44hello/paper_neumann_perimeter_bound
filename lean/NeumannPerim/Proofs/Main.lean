-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
public import NeumannPerim.Proofs.Perimeter
public import NeumannPerim.Proofs.Tests
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 1.1 and Corollary 1.2: The Sharp Neumann Perimeter Bound

Proves Theorem 1.1 (`theorem_main_finite_perimeter`, `theorem_main_infinite_perimeter`)
and Corollary 1.2 (`corollary_conj`, resolving Conjecture 8.2 of Goel 2026) of the paper:
1. Exact dilation scaling `neumannCount (dilateSet r U) t = neumannCount U (r² t)`.
2. Exact layer-cake identity for `semiclassicalConst σ n` and smooth compactly supported
   weights `w ∈ C_c^∞((0, 1))`.
3. Scaled one-sided Nie counting estimate (eq. (5.1)) combining `NieCountingBound` with
   `heatLoss_le_mul_perimeter`.
4. Smooth lower `L¹` approximation of `w_σ(t) = σ (1 - t)^{σ - 1}` on `(0, 1)` via
   `ContDiffBump (1/2 : ℝ)`.
5. **Theorem 1.1** (finite perimeter for every `σ > 0`, infinite perimeter for `σ ≥ σ_d`)
   and **Corollary 1.2** (every finite-volume open set, finite or infinite perimeter, `σ ≥ 1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Pointwise

namespace NeumannPerim

/-! ## 1. Dilation scaling of `neumannCount` -/

private theorem measure_map_inv_smul_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) :
    Measure.map (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')) (volume.restrict (dilateSet r U)) =
      ENNReal.ofReal (r ^ d) • volume.restrict U := by
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  have hme : MeasurableEmbedding e := e.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hme.measurable hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hme.measurable hs), Measure.restrict_apply hs]
  have hpre : (e ⁻¹' s) ∩ dilateSet r U = (fun y : Euc d => r • y) '' (s ∩ U) := by
    ext x
    simp only [e, Homeomorph.smulOfNeZero_apply, mem_inter_iff, mem_preimage, mem_image,
      dilateSet, mem_ofPred_eq]
    constructor
    · intro ⟨hxs, hxU⟩
      exact ⟨r⁻¹ • x, ⟨hxs, hxU⟩, smul_inv_smul₀ hr.ne' x⟩
    · rintro ⟨y, ⟨hys, hyU⟩, rfl⟩
      exact ⟨by rwa [inv_smul_smul₀ hr.ne'], by rwa [inv_smul_smul₀ hr.ne']⟩
  rw [hpre]
  change volume (r • (s ∩ U)) = _
  rw [Measure.addHaar_smul]
  simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]

private theorem memLp_comp_inv_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d))
    (f : L2Space U) :
    MemLp (fun x : Euc d => f (r⁻¹ • x)) 2 (volume.restrict (dilateSet r U)) := by
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  have hmap := measure_map_inv_smul_dilateSet hr U
  have h1 : MemLp (f : Euc d → ℂ) 2 (Measure.map e (volume.restrict (dilateSet r U))) := by
    rw [hmap]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable e.measurable.aemeasurable).mp h1

/-- Linear dilation map `L²(U) →ₗ[ℂ] L²(r U)` sending `f ↦ (x ↦ f(r⁻¹ • x))`. -/
private def scaleL2 {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) :
    L2Space U →ₗ[ℂ] L2Space (dilateSet r U) where
  toFun f := (memLp_comp_inv_smul hr U f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
    let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
    have hqmp : QuasiMeasurePreserving e (volume.restrict (dilateSet r U)) (volume.restrict U) := by
      refine ⟨e.measurable.aemeasurable, ?_⟩
      rw [measure_map_inv_smul_dilateSet hr U]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    filter_upwards [hqmp.ae (Lp.coeFn_add f g)] with x hx
    exact hx
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
    let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
    have hqmp : QuasiMeasurePreserving e (volume.restrict (dilateSet r U)) (volume.restrict U) := by
      refine ⟨e.measurable.aemeasurable, ?_⟩
      rw [measure_map_inv_smul_dilateSet hr U]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    filter_upwards [hqmp.ae (Lp.coeFn_smul c f)] with x hx
    exact hx

private theorem scaleL2_inner {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (f g : L2Space U) :
    ⟪scaleL2 hr U f, scaleL2 hr U g⟫_ℂ = ((r ^ d : ℝ) : ℂ) * ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ x : Euc d, ⟪(scaleL2 hr U f : Euc d → ℂ) x, (scaleL2 hr U g : Euc d → ℂ) x⟫_ℂ
        ∂volume.restrict (dilateSet r U)) =
      ∫ x : Euc d, ⟪(f : Euc d → ℂ) (r⁻¹ • x), (g : Euc d → ℂ) (r⁻¹ • x)⟫_ℂ
        ∂volume.restrict (dilateSet r U) := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_inv_smul hr U f),
      MemLp.coeFn_toLp (memLp_comp_inv_smul hr U g)] with x hx1 hx2
    change ⟪((memLp_comp_inv_smul hr U f).toLp _ : Euc d → ℂ) x,
      ((memLp_comp_inv_smul hr U g).toLp _ : Euc d → ℂ) x⟫_ℂ = _
    rw [hx1, hx2]
  rw [h1]
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  have hint := e.measurableEmbedding.integral_map (μ := volume.restrict (dilateSet r U))
    (g := fun y : Euc d => ⟪(f : Euc d → ℂ) y, (g : Euc d → ℂ) y⟫_ℂ)
  rw [measure_map_inv_smul_dilateSet hr U, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), Complex.real_smul] at hint
  exact hint.symm

private theorem scaleL2_norm_sq {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (f : L2Space U) :
    ‖scaleL2 hr U f‖ ^ 2 = r ^ d * ‖f‖ ^ 2 := by
  have h := congrArg RCLike.re (scaleL2_inner hr U f f)
  have hre : RCLike.re (((r ^ d : ℝ) : ℂ) * ⟪f, f⟫_ℂ) = r ^ d * RCLike.re ⟪f, f⟫_ℂ := by
    change (((r ^ d : ℝ) : ℂ) * ⟪f, f⟫_ℂ).re = r ^ d * (⟪f, f⟫_ℂ).re
    rw [Complex.re_ofReal_mul]
  rw [inner_self_eq_norm_sq, hre, inner_self_eq_norm_sq] at h
  exact h

private theorem scaleL2_toLp_continuous {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d))
    {ψ : Euc d → ℂ} (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    scaleL2 hr U ((memLp_of_continuous_hasCompactSupport (U := U) hcont hsupp).toLp ψ) =
      (memLp_of_continuous_hasCompactSupport (U := dilateSet r U)
        (hcont.comp (continuous_const_smul r⁻¹))
        (hsupp.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')))).toLp
        (fun x => ψ (r⁻¹ • x)) := by
  apply Lp.ext
  change ((memLp_comp_inv_smul hr U _).toLp _ : Euc d → ℂ) =ᵐ[volume.restrict (dilateSet r U)] _
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  have hqmp : QuasiMeasurePreserving e (volume.restrict (dilateSet r U)) (volume.restrict U) := by
    refine ⟨e.measurable.aemeasurable, ?_⟩
    rw [measure_map_inv_smul_dilateSet hr U]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  filter_upwards [hqmp.ae (MemLp.coeFn_toLp (memLp_of_continuous_hasCompactSupport (U := U) hcont hsupp))] with x hx
  exact hx

private theorem neumannCount_le_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (t : ℝ) :
    neumannCount U (r ^ 2 * t) ≤ neumannCount (dilateSet r U) t := by
  -- Build the linear map `scaleH1 : H1Space U →ₗ[ℂ] H1Space (dilateSet r U)`
  let S_amb : H1Ambient U →ₗ[ℂ] H1Ambient (dilateSet r U) :=
    { toFun := fun v => WithLp.toLp 2 (Fin.cons (scaleL2 hr U (v 0))
        (fun i : Fin d => ((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U (v i.succ)))
      map_add' := fun v w => PiLp.ext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [PiLp.add_apply, Fin.cons_zero, map_add]
        · simp only [PiLp.add_apply, Fin.cons_succ, map_add, smul_add]
      map_smul' := fun c v => PiLp.ext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [RingHom.id_apply, PiLp.smul_apply, Fin.cons_zero, map_smul]
        · simp only [RingHom.id_apply, PiLp.smul_apply, Fin.cons_succ, map_smul]
          exact smul_comm ((r⁻¹ : ℝ) : ℂ) c _ }
  have hS_mem : ∀ v : H1Space U, S_amb v.1 ∈ H1Submodule (dilateSet r U) := by
    intro v
    unfold H1Submodule
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    intro i φ hφ
    let ψ : Euc d → ℂ := fun y => φ (r • y)
    have hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ := hφ.1.comp (contDiff_id.const_smul r)
    have hψ_supp : HasCompactSupport ψ :=
      hφ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
    have hψ_tsupp : tsupport ψ ⊆ U := by
      have hsub : tsupport ψ ⊆ (fun y : Euc d => r • y) ⁻¹' tsupport φ :=
        tsupport_comp_subset_preimage φ (continuous_const_smul r)
      intro y hy
      have hmem : r • y ∈ dilateSet r U := hφ.2.2 (hsub hy)
      simpa [dilateSet, inv_smul_smul₀ hr.ne'] using hmem
    have hψ : IsSmoothCompactTest U ψ := ⟨hψ_cd, hψ_supp, hψ_tsupp⟩
    have hv := v.2
    unfold H1Submodule at hv
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    have hv0 := hv i ψ hψ
    have hpd : ∀ x : Euc d, star (partialDerivC i φ x) =
        ((r⁻¹ : ℝ) : ℂ) * star (partialDerivC i ψ (r⁻¹ • x)) := by
      intro x
      have h1 : HasFDerivAt (fun y : Euc d => r • y) (r • ContinuousLinearMap.id ℝ (Euc d)) (r⁻¹ • x) :=
        (hasFDerivAt_id _).const_smul r
      have h2 : HasFDerivAt φ (fderiv ℝ φ x) (r • (r⁻¹ • x)) := by
        rw [smul_inv_smul₀ hr.ne']
        exact (hφ.1.differentiable (by simp) x).hasFDerivAt
      have hcomp := (h2.comp (r⁻¹ • x) h1).fderiv
      have hder : partialDerivC i ψ (r⁻¹ • x) = ((r : ℝ) : ℂ) * partialDerivC i φ x := by
        unfold partialDerivC
        change fderiv ℝ (φ ∘ fun y => r • y) (r⁻¹ • x) (EuclideanSpace.single i 1) = _
        rw [hcomp]
        simp [Complex.real_smul]
      rw [hder, star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
    have hlp_d : (memLp_star_partialDerivC (i := i) hφ).toLp _ =
        ((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U ((memLp_star_partialDerivC (i := i) hψ).toLp _) := by
      have hcont_d : Continuous (fun y => star (partialDerivC i ψ y)) :=
        continuous_star.comp ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hsupp_d : HasCompactSupport (fun y => star (partialDerivC i ψ y)) :=
        HasCompactSupport.comp_left (g := fun L : Euc d →L[ℝ] ℂ => star (L (EuclideanSpace.single i 1)))
          (hψ.2.1.fderiv ℝ) (by simp)
      rw [scaleL2_toLp_continuous hr U hcont_d hsupp_d, ← MemLp.toLp_const_smul]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
      exact Eventually.of_forall fun x => by simpa [smul_eq_mul] using hpd x
    have hlp_p : (memLp_star_test hφ).toLp _ =
        scaleL2 hr U ((memLp_star_test hψ).toLp _) := by
      have hcont_p : Continuous (fun y => star (ψ y)) := continuous_star.comp hψ.1.continuous
      have hsupp_p : HasCompactSupport (fun y => star (ψ y)) :=
        HasCompactSupport.comp_left (g := star) hψ.2.1 (star_zero ℂ)
      rw [scaleL2_toLp_continuous hr U hcont_p hsupp_p]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
      exact Eventually.of_forall fun x => by simp [ψ, smul_inv_smul₀ hr.ne']
    have hwg : ∀ (W : Set (Euc d)) (f0 : Euc d → ℂ) (hf0 : IsSmoothCompactTest W f0) (w : H1Ambient W),
        weakGradFunctional W i f0 hf0 w =
          ⟪(memLp_star_partialDerivC (i := i) hf0).toLp _, w 0⟫_ℂ +
          ⟪(memLp_star_test hf0).toLp _, w i.succ⟫_ℂ := fun _ _ _ _ => rfl
    rw [hwg] at hv0 ⊢
    rw [hlp_d, hlp_p]
    change ⟪((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U ((memLp_star_partialDerivC (i := i) hψ).toLp _),
        scaleL2 hr U (v.1 0)⟫_ℂ +
      ⟪scaleL2 hr U ((memLp_star_test hψ).toLp _),
        ((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U (v.1 i.succ)⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, scaleL2_inner, scaleL2_inner]
    have hconj : (starRingEnd ℂ) ((r⁻¹ : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hconj]
    have hfact : ((r⁻¹ : ℝ) : ℂ) * (((r ^ d : ℝ) : ℂ) *
          ⟪(memLp_star_partialDerivC (i := i) hψ).toLp _, v.1 0⟫_ℂ) +
        ((r⁻¹ : ℝ) : ℂ) * (((r ^ d : ℝ) : ℂ) *
          ⟪(memLp_star_test hψ).toLp _, v.1 i.succ⟫_ℂ) =
        ((r⁻¹ : ℝ) : ℂ) * ((r ^ d : ℝ) : ℂ) *
          (⟪(memLp_star_partialDerivC (i := i) hψ).toLp _, v.1 0⟫_ℂ +
           ⟪(memLp_star_test hψ).toLp _, v.1 i.succ⟫_ℂ) := by ring
    rw [hfact, hv0, mul_zero]
  let scaleH1 : H1Space U →ₗ[ℂ] H1Space (dilateSet r U) :=
    { toFun := fun v => ⟨S_amb v.1, hS_mem v⟩
      map_add' := fun v w => Subtype.ext (S_amb.map_add v.1 w.1)
      map_smul' := fun c v => Subtype.ext (S_amb.map_smul c v.1) }
  have hinj : Function.Injective scaleH1 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_amb : S_amb v.1 = 0 := congrArg Subtype.val hv
    apply Subtype.ext
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · have hk0 : scaleL2 hr U (v.1 0) = 0 := by
        have h0 := congrArg (fun w : H1Ambient (dilateSet r U) => w 0) hv_amb
        exact h0
      have hn0 := scaleL2_norm_sq hr U (v.1 0)
      rw [hk0, norm_zero, zero_pow two_ne_zero] at hn0
      have hpos : (0 : ℝ) < r ^ d := pow_pos hr d
      by_contra hne
      have hsq : 0 < ‖v.1 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      nlinarith
    · have hki : ((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U (v.1 i.succ) = 0 := by
        have hi := congrArg (fun w : H1Ambient (dilateSet r U) => w i.succ) hv_amb
        exact hi
      have hne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')
      have h0 : scaleL2 hr U (v.1 i.succ) = 0 := (smul_eq_zero.mp hki).resolve_left hne
      have hn0 := scaleL2_norm_sq hr U (v.1 i.succ)
      rw [h0, norm_zero, zero_pow two_ne_zero] at hn0
      have hpos : (0 : ℝ) < r ^ d := pow_pos hr d
      by_contra hne2
      have hsq : 0 < ‖v.1 i.succ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne2)
      nlinarith
  -- Push forward any finite-dimensional subspace W
  refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
  let W' : Submodule ℂ (H1Space (dilateSet r U)) := W.map scaleH1
  have hfin' : FiniteDimensional ℂ W' := Module.Finite.map W scaleH1
  have hrank : Module.finrank ℂ W' = Module.finrank ℂ W := by
    have hW'_eq : W' = LinearMap.range (scaleH1.domRestrict W) := by
      ext y; simp [W', Submodule.mem_map]
    rw [hW'_eq]
    exact LinearMap.finrank_range_of_inj fun x y hxy => Subtype.ext (hinj hxy)
  have hW' : ∀ v : W', v ≠ 0 →
      (∑ i : Fin d, ‖((v : H1Space (dilateSet r U)).1 : H1Ambient (dilateSet r U)) i.succ‖ ^ 2) <
        t * ‖((v : H1Space (dilateSet r U)).1 : H1Ambient (dilateSet r U)) 0‖ ^ 2 := by
    rintro ⟨v', hv'⟩ hne
    rcases Submodule.mem_map.mp hv' with ⟨v, hvW, rfl⟩
    have hv_ne : (⟨v, hvW⟩ : W) ≠ 0 := by
      intro h; apply hne; apply Subtype.ext
      have hv0 : v = 0 := congrArg Subtype.val h
      simp [hv0]
    have hlt := hW ⟨v, hvW⟩ hv_ne
    have h0_sq : ‖((scaleH1 v).1 : H1Ambient (dilateSet r U)) 0‖ ^ 2 = r ^ d * ‖v.1 0‖ ^ 2 := by
      change ‖scaleL2 hr U (v.1 0)‖ ^ 2 = _
      exact scaleL2_norm_sq hr U (v.1 0)
    have hi_sq : ∀ i : Fin d,
        ‖((scaleH1 v).1 : H1Ambient (dilateSet r U)) i.succ‖ ^ 2 =
        r⁻¹ ^ 2 * r ^ d * ‖v.1 i.succ‖ ^ 2 := fun i => by
      change ‖((r⁻¹ : ℝ) : ℂ) • scaleL2 hr U (v.1 i.succ)‖ ^ 2 = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        mul_pow, scaleL2_norm_sq hr U (v.1 i.succ), mul_assoc]
    simp_rw [hi_sq, h0_sq, ← Finset.mul_sum]
    have hpos : 0 < r⁻¹ ^ 2 * r ^ d := by positivity
    have hrhs : t * (r ^ d * ‖v.1 0‖ ^ 2) = (r⁻¹ ^ 2 * r ^ d) * (r ^ 2 * t * ‖v.1 0‖ ^ 2) := by
      field_simp [hr.ne']
    rw [hrhs]
    exact mul_lt_mul_of_pos_left hlt hpos
  rw [← hrank]
  exact le_iSup_of_le W' (le_iSup_of_le hfin' (le_iSup_of_le hW' le_rfl))

/-- Exact dilation scaling of the Neumann counting function:
`N(r U, t) = N(U, r² t)` for every `r > 0`, `U ⊂ ℝ^d`, and `t ∈ ℝ`. -/
theorem neumannCount_dilateSet {d : ℕ} {r : ℝ} (hr : 0 < r) (U : Set (Euc d)) (t : ℝ) :
    neumannCount (dilateSet r U) t = neumannCount U (r ^ 2 * t) := by
  apply le_antisymm
  · have hback := neumannCount_le_dilateSet (inv_pos.mpr hr) (dilateSet r U) (r ^ 2 * t)
    have hset : dilateSet r⁻¹ (dilateSet r U) = U := by
      ext x; simp [dilateSet, smul_smul, inv_mul_cancel₀ hr.ne']
    have ht : r⁻¹ ^ 2 * (r ^ 2 * t) = t := by rw [inv_pow]; field_simp [hr.ne']
    rwa [hset, ht] at hback
  · exact neumannCount_le_dilateSet hr U t

/-! ## 2. Layer-cake integration for `semiclassicalConst` and smooth weights -/

theorem volume_unitBall_lt_top (n : ℕ) :
    volume {p : Euc n | ‖p‖ < 1} < ⊤ := by
  have heq : {p : Euc n | ‖p‖ < 1} = Metric.ball (0 : Euc n) 1 := by
    ext p; simp [Metric.mem_ball, dist_zero_right]
  rw [heq]
  exact measure_ball_lt_top

theorem semiclassicalConst_zero_eq (n : ℕ) :
    semiclassicalConst 0 n = (2 * Real.pi) ^ (-(n : ℝ)) * (volume {p : Euc n | ‖p‖ < 1}).toReal := by
  unfold semiclassicalConst
  simp only [Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem semiclassicalConst_nonneg {σ : ℝ} (n : ℕ) : 0 ≤ semiclassicalConst σ n := by
  unfold semiclassicalConst
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun p hp => ?_
  have h1 : ‖p‖ ^ 2 ≤ 1 := by
    have hlt : ‖p‖ < 1 := hp
    nlinarith [norm_nonneg p]
  exact Real.rpow_nonneg (by linarith) σ

/-- General layer-cake formula on `ℝ^n` (`n ≥ 1`): for any integrable nonnegative weight `w` on `(0, 1)`,
`(2π)^{-n} ∫_{‖p‖ < 1} (∫_{‖p‖²}^1 w(t) dt) dp = L_{0, n} ∫_0^1 w(t) t^{n/2} dt`. -/
theorem layer_integral_ball {n : ℕ} (_hn : 1 ≤ n) {w : ℝ → ℝ}
    (_hw_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1)) :
    (2 * Real.pi) ^ (-(n : ℝ)) *
        ∫ p in {p : Euc n | ‖p‖ < 1}, (∫ t in Set.Ioo (‖p‖ ^ 2) 1, w t) =
      semiclassicalConst 0 n * ∫ t in Set.Ioo (0 : ℝ) 1, w t * t ^ ((n : ℝ) / 2) := by
  rw [semiclassicalConst_zero_eq, mul_assoc]
  congr 1
  let B : Set (Euc n) := {p : Euc n | ‖p‖ < 1}
  have hB_meas : MeasurableSet B := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB_fin : volume B < ⊤ := volume_unitBall_lt_top n
  let Q : Set (Euc n × ℝ) := {q | ‖q.1‖ ^ 2 < q.2}
  have hQ_meas : MeasurableSet Q :=
    measurableSet_lt ((continuous_norm.pow 2).measurable.comp measurable_fst) measurable_snd
  have hprod : Integrable (Q.indicator (fun q : Euc n × ℝ => w q.2))
      ((volume.restrict B).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hdom : Integrable (fun q : Euc n × ℝ => ‖w q.2‖)
        ((volume.restrict B).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      have h1 : Integrable (fun _ : Euc n => (1 : ℝ)) (volume.restrict B) := integrableOn_const hB_fin.ne
      simpa using h1.mul_prod hw_int.norm
    have hm : AEStronglyMeasurable (Q.indicator (fun q : Euc n × ℝ => w q.2))
        ((volume.restrict B).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      (hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict B))).indicator hQ_meas
    refine hdom.mono' hm (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ Q
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq, norm_zero]; exact norm_nonneg _
  have hswap := integral_integral_swap (f := fun p t => Q.indicator (fun q : Euc n × ℝ => w q.2) (p, t)) hprod
  have hlhs : (∫ p in B, ∫ t in Set.Ioo (0 : ℝ) 1, Q.indicator (fun q : Euc n × ℝ => w q.2) (p, t)) =
      ∫ p in B, ∫ t in Set.Ioo (‖p‖ ^ 2) 1, w t := by
    refine setIntegral_congr_fun hB_meas fun p _ => ?_
    have heq : (fun t : ℝ => Q.indicator (fun q : Euc n × ℝ => w q.2) (p, t)) =
        (Set.Ioi (‖p‖ ^ 2)).indicator w := by
      ext t; by_cases ht : ‖p‖ ^ 2 < t
      · rw [Set.indicator_of_mem (show (p, t) ∈ Q from ht),
          Set.indicator_of_mem (show t ∈ Set.Ioi (‖p‖ ^ 2) from ht)]
      · rw [Set.indicator_of_notMem (show (p, t) ∉ Q from ht),
          Set.indicator_of_notMem (show t ∉ Set.Ioi (‖p‖ ^ 2) from ht)]
    rw [heq, setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (‖p‖ ^ 2) = Set.Ioo (‖p‖ ^ 2) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_le_of_lt (sq_nonneg _) h1, h2⟩, h1⟩⟩
    rw [hinter]
  have hrhs : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ p in B, Q.indicator (fun q : Euc n × ℝ => w q.2) (p, t)) =
      (volume B).toReal * ∫ t in Set.Ioo (0 : ℝ) 1, w t * t ^ ((n : ℝ) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have heq : (fun p : Euc n => Q.indicator (fun q : Euc n × ℝ => w q.2) (p, t)) =
        ({p : Euc n | ‖p‖ ^ 2 < t}).indicator (fun _ => w t) := by
      ext p; by_cases hp : ‖p‖ ^ 2 < t
      · rw [Set.indicator_of_mem (show (p, t) ∈ Q from hp),
          Set.indicator_of_mem (show p ∈ {p : Euc n | ‖p‖ ^ 2 < t} from hp)]
      · rw [Set.indicator_of_notMem (show (p, t) ∉ Q from hp),
          Set.indicator_of_notMem (show p ∉ {p : Euc n | ‖p‖ ^ 2 < t} from hp)]
    have hm_ball : MeasurableSet {p : Euc n | ‖p‖ ^ 2 < t} :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
    rw [heq, setIntegral_indicator hm_ball, setIntegral_const, smul_eq_mul]
    have hinter : B ∩ {p : Euc n | ‖p‖ ^ 2 < t} = dilateSet (Real.sqrt t) B := by
      ext p
      simp only [B, dilateSet, mem_inter_iff, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht.1))]
      constructor
      · intro ⟨_, h2⟩
        have hlt : ‖p‖ < Real.sqrt t := by
          rw [← Real.sqrt_sq (norm_nonneg p)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
        rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr ht.1), mul_one]; exact hlt
      · intro h1
        rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr ht.1), mul_one] at h1
        have hsq : ‖p‖ ^ 2 < t := by
          have := mul_self_lt_mul_self (norm_nonneg p) h1
          simpa [Real.mul_self_sqrt ht.1.le, sq] using this
        have hlt1 : ‖p‖ < 1 := by
          have : ‖p‖ ^ 2 < 1 ^ 2 := by linarith [ht.2]
          nlinarith [norm_nonneg p]
        exact ⟨hlt1, hsq⟩
    rw [hinter]
    change (volume (dilateSet (Real.sqrt t) B)).toReal * w t = _
    rw [volume_dilateSet (Real.sqrt_pos.mpr ht.1) B, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg t) n)]
    have hpow : Real.sqrt t ^ n = t ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul ht.1.le]
      congr 1; ring
    rw [hpow]
    ring
  rw [← hlhs, hswap, hrhs]

/-- Exact layer-cake formula for `semiclassicalConst σ n` (`σ > 0`, `n ≥ 1`). -/
theorem semiclassicalConst_eq_layer {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    semiclassicalConst σ n =
      semiclassicalConst 0 n *
        ∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1)) * t ^ ((n : ℝ) / 2) := by
  have hw_int : IntegrableOn (fun t : ℝ => σ * (1 - t) ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < σ - 1) |>.1.mono_set Ioo_subset_Ioc_self
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).integrableOn_comp_preimage
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (f := fun u : ℝ => u ^ (σ - 1)) (s := Set.Ioo 0 1)
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hmp
    exact (hmp.mpr h1).const_mul σ
  have hlayer := layer_integral_ball hn (w := fun t => σ * (1 - t) ^ (σ - 1))
    (fun t ht => mul_nonneg hσ.le (Real.rpow_nonneg (by linarith [ht.2]) _)) hw_int
  rw [← hlayer]
  unfold semiclassicalConst
  congr 1
  refine setIntegral_congr_fun (isOpen_lt continuous_norm continuous_const).measurableSet fun p hp => ?_
  have hp1 : ‖p‖ ^ 2 < 1 := by
    have hlt : ‖p‖ < 1 := hp
    nlinarith [norm_nonneg p]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp1.le]
  have hchg := intervalIntegral.integral_comp_sub_left (fun u : ℝ => σ * u ^ (σ - 1)) (1 : ℝ)
    (a := ‖p‖ ^ 2) (b := 1)
  simp only [sub_self] at hchg
  rw [hchg, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have hsub : σ - 1 + 1 = σ := by ring
  rw [hsub, Real.zero_rpow hσ.ne', sub_zero]
  field_simp [hσ.ne']

/-! ## 3. Smooth compactly supported weights `w ∈ C_c^∞((0, 1))` and their test functions `q` -/

/-- A smooth nonnegative weight `w` compactly supported strictly inside `(0, 1)`. -/
def IsSmoothWeightOnUnit (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
  (∀ t : ℝ, 0 ≤ w t) ∧
  (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ t : ℝ, t ∉ Set.Ioo a b → w t = 0)

/-- Integrated test function `q(s) = ∫_s^1 w(t) dt` associated to a weight `w`. -/
def testQOfWeight (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in s..1, w t

theorem hasDerivAt_testQOfWeight {w : ℝ → ℝ} (hw : IsSmoothWeightOnUnit w) (s : ℝ) :
    HasDerivAt (testQOfWeight w) (-w s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hw.1.continuous.intervalIntegrable 1 s)
    (hw.1.continuous.stronglyMeasurableAtFilter _ _)
    hw.1.continuous.continuousAt
  have hneg := h.neg
  refine hneg.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  unfold testQOfWeight
  rw [intervalIntegral.integral_symm 1 x]
  rfl

theorem isSmoothTestQ_of_weight {w : ℝ → ℝ} (hw : IsSmoothWeightOnUnit w) :
    IsSmoothTestQ (testQOfWeight w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hasDerivAt_testQOfWeight hw s).differentiableAt, ?_⟩
    have hdeq : deriv (testQOfWeight w) = fun s => -w s := by
      ext s; exact (hasDerivAt_testQOfWeight hw s).deriv
    rw [hdeq]
    exact hw.1.neg
  · intro s t _ hst
    have hanti : Antitone (testQOfWeight w) :=
      antitone_of_deriv_nonpos (fun x => (hasDerivAt_testQOfWeight hw x).differentiableAt)
        fun x => by rw [(hasDerivAt_testQOfWeight hw x).deriv]; linarith [hw.2.1 x]
    exact hanti hst
  · refine ⟨1, zero_lt_one, fun s hs => ?_⟩
    obtain ⟨a, b, _, _, hb1, hw0⟩ := hw.2.2
    unfold testQOfWeight
    rw [intervalIntegral.integral_symm 1 s, neg_eq_zero]
    have hzero : ∫ t in (1 : ℝ)..s, w t = ∫ _ in (1 : ℝ)..s, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs] at ht
      apply hw0
      intro hmem
      linarith [ht.1, hmem.2]
    rw [hzero, intervalIntegral.integral_zero]

theorem neumannSpecTrace_testQOfWeight {d : ℕ} (V : Set (Euc d)) {w : ℝ → ℝ}
    (hw : IsSmoothWeightOnUnit w) :
    neumannSpecTrace V (testQOfWeight w) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (w t) * neumannCount V t := by
  unfold neumannSpecTrace
  obtain ⟨a, b, ha0, _, hb1, hw0⟩ := hw.2.2
  have hd : ∀ t : ℝ, -deriv (testQOfWeight w) t = w t := fun t => by
    rw [(hasDerivAt_testQOfWeight hw t).deriv, neg_neg]
  simp_rw [hd]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases h1 : t ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from h1.1), Set.indicator_of_mem h1]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h2]
      have hnot : t ∉ Set.Ioo a b := fun h => h1 ⟨lt_trans ha0 h.1, lt_trans h.2 hb1⟩
      simp [hw0 t hnot]
    · rw [Set.indicator_of_notMem h2]

theorem integral_testQOfWeight {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : IsSmoothWeightOnUnit w) :
    (2 * Real.pi) ^ (-(n : ℝ)) * ∫ p : Euc n, testQOfWeight w (‖p‖ ^ 2) =
      semiclassicalConst 0 n * ∫ t in Set.Ioo (0 : ℝ) 1, w t * t ^ ((n : ℝ) / 2) := by
  have hlayer := layer_integral_ball hn (w := w) (fun t _ => hw.2.1 t)
    (hw.1.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [← hlayer]
  congr 1
  have hsupp : ∀ p : Euc n, 1 ≤ ‖p‖ → testQOfWeight w (‖p‖ ^ 2) = 0 := by
    intro p hp
    have hp2 : 1 ≤ ‖p‖ ^ 2 := by nlinarith
    obtain ⟨a, b, _, _, hb1, hw0⟩ := hw.2.2
    unfold testQOfWeight
    rw [intervalIntegral.integral_symm 1 (‖p‖ ^ 2), neg_eq_zero]
    have hzero : ∫ t in (1 : ℝ)..(‖p‖ ^ 2), w t = ∫ _ in (1 : ℝ)..(‖p‖ ^ 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hp2] at ht
      apply hw0
      intro hmem
      linarith [ht.1, hmem.2]
    rw [hzero, intervalIntegral.integral_zero]
  have hbm : MeasurableSet {p : Euc n | ‖p‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← integral_indicator hbm]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : ‖p‖ < 1
  · rw [Set.indicator_of_mem (show p ∈ {p : Euc n | ‖p‖ < 1} from hp)]
    have hp1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    dsimp only [testQOfWeight]
    rw [intervalIntegral.integral_of_le hp1, integral_Ioc_eq_integral_Ioo]
  · rw [Set.indicator_of_notMem (show p ∉ {p : Euc n | ‖p‖ < 1} from hp)]
    exact hsupp p (not_lt.mp hp)

/-- Smooth lower `L¹` approximation of `w_σ(t) = σ (1 - t)^{σ - 1}` on `(0, 1)` by
`IsSmoothWeightOnUnit w`, using `ContDiffBump (1/2 : ℝ)`. -/
theorem exists_smooth_lower_weight {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ → ℝ, IsSmoothWeightOnUnit w ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, w t ≤ σ * (1 - t) ^ (σ - 1)) ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) < δ := by
  -- Choose ε₀ ∈ (0, 1/4) so that (1 - (1 - ε₀)^σ) + ε₀^σ < δ
  have htend : Tendsto (fun ε : ℝ => (1 - (1 - ε) ^ σ) + ε ^ σ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (1 - ε) ^ σ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ => (1 - ε) ^ σ) 0 :=
        ((continuous_const.sub continuous_id).continuousAt).rpow_const (Or.inl (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => ε ^ σ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => ε ^ σ) 0 := continuousAt_id.rpow_const (Or.inr hσ.le)
      simpa [Real.zero_rpow hσ.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
  have hev := (htend.eventually (gt_mem_nhds hδ)).and
    ((Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨ε₀, hsmall, hε₀_pos, hε₀_lt⟩ := hev.exists
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - ε₀, 1 / 2 - ε₀ / 2, by linarith, by linarith⟩
  let w : ℝ → ℝ := fun t => if 0 < t ∧ t < 1 then b t * (σ * (1 - t) ^ (σ - 1)) else 0
  have hb_zero_outside : ∀ t : ℝ, t ∉ Set.Ioo (ε₀ / 2) (1 - ε₀ / 2) → b t = 0 := by
    intro t ht
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    by_contra hlt
    push Not at hlt
    have habs : |t - 1 / 2| < 1 / 2 - ε₀ / 2 := hlt
    rw [abs_lt] at habs
    exact ht ⟨by linarith, by linarith⟩
  have hw_zero_outside : ∀ t : ℝ, t ∉ Set.Ioo (ε₀ / 2) (1 - ε₀ / 2) → w t = 0 := by
    intro t ht
    simp only [w, hb_zero_outside t ht, zero_mul, ite_self]
  have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Set.Ioo (ε₀ / 4) (1 - ε₀ / 4)
    · have heq : w =ᶠ[𝓝 t] fun x => b x * (σ * (1 - x) ^ (σ - 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
        have h01 : 0 < x ∧ x < 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp [w, h01]
      have hne0 : 1 - t ≠ 0 := by linarith [ht.2]
      have hpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : ℝ => (1 - x) ^ (σ - 1)) t :=
        ((contDiff_const.sub contDiff_id).contDiffAt).rpow_const_of_ne hne0
      exact ((b.contDiff.contDiffAt).mul (contDiffAt_const.mul hpow)).congr_of_eventuallyEq heq
    · have heq : w =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen (Set.Icc (ε₀ / 2) (1 - ε₀ / 2))ᶜ := isClosed_Icc.isOpen_compl
        have ht_mem : t ∈ (Set.Icc (ε₀ / 2) (1 - ε₀ / 2))ᶜ := by
          intro hmem
          exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        filter_upwards [hopen.mem_nhds ht_mem] with x hx
        exact hw_zero_outside x fun h => hx ⟨h.1.le, h.2.le⟩
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hw_nn : ∀ t : ℝ, 0 ≤ w t := fun t => by
    dsimp only [w]
    split_ifs with h
    · exact mul_nonneg b.nonneg (mul_nonneg hσ.le (Real.rpow_nonneg (by linarith [h.2]) _))
    · exact le_rfl
  have hw_unit : IsSmoothWeightOnUnit w :=
    ⟨hw_cd, hw_nn, ⟨ε₀ / 2, 1 - ε₀ / 2, by linarith, by linarith, by linarith, hw_zero_outside⟩⟩
  have hw_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, w t ≤ σ * (1 - t) ^ (σ - 1) := fun t ht => by
    simp only [w, ht.1, ht.2, and_self, ite_true]
    have hnn : 0 ≤ σ * (1 - t) ^ (σ - 1) := mul_nonneg hσ.le (Real.rpow_nonneg (by linarith [ht.2]) _)
    nlinarith [b.le_one (x := t)]
  have hw_eq_mid : ∀ t ∈ Set.Icc ε₀ (1 - ε₀), w t = σ * (1 - t) ^ (σ - 1) := fun t ht => by
    have h01 : 0 < t ∧ t < 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb1 : b t = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 - ε₀) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 2 - ε₀
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simp [w, h01, hb1]
  have hwσ_int : IntegrableOn (fun t : ℝ => σ * (1 - t) ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < σ - 1) |>.1.mono_set Ioo_subset_Ioc_self
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).integrableOn_comp_preimage
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (f := fun u : ℝ => u ^ (σ - 1)) (s := Set.Ioo 0 1)
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hmp
    exact (hmp.mpr h1).const_mul σ
  have hdiff_int : IntegrableOn (fun t : ℝ => σ * (1 - t) ^ (σ - 1) - w t) (Set.Ioo (0 : ℝ) 1) :=
    hwσ_int.sub (hw_cd.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hbound_int : (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) ≤
      (1 - (1 - ε₀) ^ σ) + ε₀ ^ σ := by
    let S : Set ℝ := Set.Ioo (0 : ℝ) ε₀ ∪ Set.Ioo (1 - ε₀) 1
    have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
    have hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro t ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    have hpw : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        σ * (1 - t) ^ (σ - 1) - w t ≤ S.indicator (fun x => σ * (1 - x) ^ (σ - 1)) t := by
      intro t ht
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS]; linarith [hw_nn t]
      · rw [Set.indicator_of_notMem htS]
        have hmid : t ∈ Set.Icc ε₀ (1 - ε₀) := by
          constructor
          · by_contra hlt; exact htS (Or.inl ⟨ht.1, not_le.mp hlt⟩)
          · by_contra hlt; exact htS (Or.inr ⟨not_le.mp hlt, ht.2⟩)
        rw [hw_eq_mid t hmid, sub_self]
    have hint_ind : IntegrableOn (S.indicator (fun x : ℝ => σ * (1 - x) ^ (σ - 1))) (Set.Ioo (0 : ℝ) 1) :=
      hwσ_int.indicator hS_meas
    have hle1 : (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) ≤
        ∫ t in S, σ * (1 - t) ^ (σ - 1) := by
      calc ∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1, S.indicator (fun x => σ * (1 - x) ^ (σ - 1)) t :=
            setIntegral_mono_on hdiff_int hint_ind measurableSet_Ioo hpw
        _ = ∫ t in Set.Ioo (0 : ℝ) 1 ∩ S, σ * (1 - t) ^ (σ - 1) := setIntegral_indicator hS_meas
        _ = ∫ t in S, σ * (1 - t) ^ (σ - 1) := by rw [Set.inter_eq_right.mpr hS_sub]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) ε₀) (Set.Ioo (1 - ε₀) 1) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
    have hS_split : (∫ t in S, σ * (1 - t) ^ (σ - 1)) =
        (∫ t in Set.Ioo (0 : ℝ) ε₀, σ * (1 - t) ^ (σ - 1)) +
        (∫ t in Set.Ioo (1 - ε₀) 1, σ * (1 - t) ^ (σ - 1)) :=
      setIntegral_union hdisj measurableSet_Ioo
        (hwσ_int.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
        (hwσ_int.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
    have hpart1 : (∫ t in Set.Ioo (0 : ℝ) ε₀, σ * (1 - t) ^ (σ - 1)) = 1 - (1 - ε₀) ^ σ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε₀_pos.le]
      have hchg := intervalIntegral.integral_comp_sub_left (fun u : ℝ => σ * u ^ (σ - 1)) (1 : ℝ)
        (a := 0) (b := ε₀)
      simp only [sub_zero] at hchg
      rw [hchg, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, by
          intro hmem
          rw [Set.uIcc_of_le (by linarith : 1 - ε₀ ≤ 1)] at hmem
          linarith [hmem.1]⟩)]
      have hsub : σ - 1 + 1 = σ := by ring
      rw [hsub, Real.one_rpow]
      field_simp [hσ.ne']
    have hpart2 : (∫ t in Set.Ioo (1 - ε₀) 1, σ * (1 - t) ^ (σ - 1)) = ε₀ ^ σ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 1 - ε₀ ≤ 1)]
      have hchg := intervalIntegral.integral_comp_sub_left (fun u : ℝ => σ * u ^ (σ - 1)) (1 : ℝ)
        (a := 1 - ε₀) (b := 1)
      have h1 : 1 - (1 - ε₀) = ε₀ := by ring
      simp only [sub_self, h1] at hchg
      rw [hchg, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have hsub : σ - 1 + 1 = σ := by ring
      rw [hsub, Real.zero_rpow hσ.ne', sub_zero]
      field_simp [hσ.ne']
    linarith
  exact ⟨w, hw_unit, hw_le, lt_of_le_of_lt hbound_int hsmall⟩

/-! ## 4. Scaled Nie bound (eq. (5.1)) and Riesz-mean scaling -/

/-- Constant `C_d = 3500 d L_{0, d} heatMomentConst d` appearing in eq. (5.1) of the paper. -/
def nieRemainderConst (d : ℕ) : ℝ :=
  3500 * (d : ℝ) * semiclassicalConst 0 d * heatMomentConst d

theorem nieRemainderConst_nonneg (d : ℕ) : 0 ≤ nieRemainderConst d := by
  unfold nieRemainderConst
  have h1 := semiclassicalConst_nonneg (σ := 0) d
  have h2 := heatMomentConst_nonneg d
  positivity

/-- **Equation (5.1)** of the paper: combining `[Nie, Thm 1.3 (6)]` with the heat-loss
perimeter estimate `heatLoss_le_mul_perimeter` and dilation scaling gives
`L_{0, d} |h⁻¹ Ω| t^{d/2} - C_d h^{-(d-1)} Per(Ω) t^{(d-1)/2} ≤ N(h⁻¹ Ω, t)`. -/
theorem nie_lower_bound_scaled {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hNie : NieCountingBound d) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    ENNReal.ofReal
      (semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω) * t ^ ((d : ℝ) / 2) -
        nieRemainderConst d * (h ^ (-((d : ℝ) - 1))) * perReal Ω * t ^ (((d : ℝ) - 1) / 2)) ≤
      neumannCount (dilateSet h⁻¹ Ω) t := by
  have hV := isFiniteVolOpen_dilateSet (inv_pos.mpr hh) hΩ
  have hbase := hNie (dilateSet h⁻¹ Ω) hV t ht
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbase
  have hP_dil : perimeter (dilateSet h⁻¹ Ω) ≠ ⊤ := by
    rw [perimeter_dilateSet (by omega) (inv_pos.mpr hh) Ω]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_per.ne
  have hper_dil : perReal (dilateSet h⁻¹ Ω) = h ^ (-((d : ℝ) - 1)) * perReal Ω := by
    unfold perReal
    rw [perimeter_dilateSet (by omega) (inv_pos.mpr hh) Ω, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hh.le) _)]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hh.le]
    congr 1
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
    linarith
  have hhl := heatLoss_le_mul_perimeter hV.1.measurableSet hV.2.2.ne hP_dil
    (Real.rpow_pos_of_pos ht (-(1 / 2 : ℝ)))
  rw [hper_dil] at hhl
  have htpow : t ^ ((d : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) = t ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add ht]
    congr 1; ring
  have hL0 : 0 ≤ semiclassicalConst 0 d := semiclassicalConst_nonneg d
  have ht_nn : 0 ≤ t ^ ((d : ℝ) / 2) := Real.rpow_nonneg ht.le _
  have hmul : 3500 * (d : ℝ) * heatLoss (dilateSet h⁻¹ Ω) (t ^ (-(1 / 2 : ℝ))) ≤
      3500 * (d : ℝ) * (heatMomentConst d * t ^ (-(1 / 2 : ℝ)) * (h ^ (-((d : ℝ) - 1)) * perReal Ω)) :=
    mul_le_mul_of_nonneg_left hhl (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_nonneg hL0 ht_nn)
  unfold nieRemainderConst
  have hrew : semiclassicalConst 0 d * t ^ ((d : ℝ) / 2) *
        (3500 * (d : ℝ) * (heatMomentConst d * t ^ (-(1 / 2 : ℝ)) * (h ^ (-((d : ℝ) - 1)) * perReal Ω))) =
      3500 * (d : ℝ) * semiclassicalConst 0 d * heatMomentConst d *
        h ^ (-((d : ℝ) - 1)) * perReal Ω * t ^ (((d : ℝ) - 1) / 2) := by
    calc _ = 3500 * (d : ℝ) * semiclassicalConst 0 d * heatMomentConst d *
            h ^ (-((d : ℝ) - 1)) * perReal Ω * (t ^ ((d : ℝ) / 2) * t ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [htpow]
  rw [hrew] at hmul2
  nlinarith

/-- Rescaling `neumannRieszMean Ω σ (h⁻²)` to the unit energy interval `(0, 1)` on `h⁻¹ Ω`. -/
theorem neumannRieszMean_eq_scaled {d : ℕ} (Ω : Set (Euc d)) {σ h : ℝ} (_hσ : 0 < σ) (hh : 0 < h) :
    neumannRieszMean Ω σ (h ^ (-2 : ℝ)) =
      ENNReal.ofReal ((h ^ (-2 : ℝ)) ^ σ) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (σ * (1 - t) ^ (σ - 1)) * neumannCount (dilateSet h⁻¹ Ω) t := by
  set E : ℝ := h ^ (-2 : ℝ)
  have hE : 0 < E := Real.rpow_pos_of_pos hh _
  have hE_eq : h⁻¹ ^ 2 = E := by
    unfold E
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hh.le]; norm_num
  unfold neumannRieszMean
  have hinj : InjOn (fun t : ℝ => E * t) (Set.Ioo 0 1) :=
    fun a _ b _ hab => mul_left_cancel₀ hE.ne' hab
  have himg : (fun t : ℝ => E * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 E := by
    ext s; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨mul_pos hE h0, by nlinarith⟩
    · intro ⟨h0, h1⟩
      refine ⟨E⁻¹ * s, ⟨mul_pos (inv_pos.mpr hE) h0, ?_⟩, mul_inv_cancel_left₀ hE.ne' s⟩
      rw [inv_mul_lt_iff₀ hE, mul_one]; exact h1
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => E * x) E (Set.Ioo 0 1) t :=
    fun t _ =>
      have hd1 : HasDerivAt (fun x : ℝ => E * x) E t := by simpa using (hasDerivAt_id t).const_mul E
      hd1.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [abs_of_pos hE, neumannCount_dilateSet (inv_pos.mpr hh) Ω t, hE_eq]
  have h1 : E - E * t = E * (1 - t) := by ring
  rw [h1, Real.mul_rpow hE.le (by linarith [ht.2])]
  have hpow : E ^ σ = E * E ^ (σ - 1) := by
    conv_lhs => rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hE, Real.rpow_one]
  rw [← mul_assoc (ENNReal.ofReal E), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal (E ^ σ)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hE.le σ), hpow]
  congr 2
  ring

/-! ## 5. Theorem 1.1 and Corollary 1.2 -/

/-- **Theorem 1.1 (`main`), finite-perimeter case**: For every `d ≥ 2`, every open set
`Ω ⊂ ℝ^d` with `0 < |Ω| < ∞` and finite De Giorgi perimeter `P = Per(Ω) < ∞`, and every `σ > 0`,
`liminf_{E → ∞} E^{-σ - (d-1)/2} (R_σ(Ω, E) - L_{σ, d} |Ω| E^{σ + d/2}) ≥ (1/4) L_{σ, d-1} P`. -/
theorem theorem_main_finite_perimeter {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    (hNie : NieCountingBound d)
    {σ : ℝ} (hσ : 0 < σ) :
    (((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω : ℝ) : EReal) ≤
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop := by
  have hd1 : 1 ≤ d - 1 := by omega
  -- Change of variable E = h^{-2} via E ↦ E^{-(1/2)}: `Tendsto (fun E => E ^ (-(1/2 : ℝ))) atTop (𝓝[>] 0)`
  have hpull : Filter.liminf (fun h : ℝ => normalizedRieszExcess Ω σ (h ^ (-2 : ℝ))) (𝓝[>] (0 : ℝ)) ≤
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop := by
    have hE_to_h : Tendsto (fun E : ℝ => E ^ (-(1 / 2 : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2),
        (eventually_gt_atTop (0 : ℝ)).mono fun E hE => Real.rpow_pos_of_pos hE _⟩
    have hcomp : Filter.liminf (fun h : ℝ => normalizedRieszExcess Ω σ (h ^ (-2 : ℝ))) (𝓝[>] (0 : ℝ)) ≤
        Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ ((E ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ))) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hE_to_h.eventually (Filter.eventually_lt_of_lt_liminf ha (by isBoundedDefault))] with E hE
      exact hE.le
    refine hcomp.trans_eq ?_
    refine Filter.liminf_congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    rw [← Real.rpow_mul hE.le]
    have h1 : -(1 / 2 : ℝ) * (-2 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  refine le_trans ?_ hpull
  -- Show for every δ > 0: `(1/4) L_{σ, d-1} P - δ * ((1/4) L_{0, d-1} P + C_d P) ≤ liminf_{h → 0⁺}`
  set C_err : ℝ := (1 / 4 : ℝ) * semiclassicalConst 0 (d - 1) * perReal Ω + nieRemainderConst d * perReal Ω
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ((((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω) - δ * C_err : ℝ) : EReal) ≤
      Filter.liminf (fun h : ℝ => normalizedRieszExcess Ω σ (h ^ (-2 : ℝ))) (𝓝[>] (0 : ℝ)) := by
    intro δ hδ
    obtain ⟨w, hw, hw_le, hw_small⟩ := exists_smooth_lower_weight hσ hδ
    set q := testQOfWeight w
    have hq := isSmoothTestQ_of_weight hw
    have hwσ_int : IntegrableOn (fun t : ℝ => σ * (1 - t) ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (σ - 1)) (Set.Ioo (0 : ℝ) 1) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < σ - 1) |>.1.mono_set Ioo_subset_Ioc_self
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).integrableOn_comp_preimage
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (f := fun u : ℝ => u ^ (σ - 1)) (s := Set.Ioo 0 1)
      have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hpre] at hmp
      exact (hmp.mpr h1).const_mul σ
    have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1) :=
      hw.1.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    -- Step 1: Pointwise comparison for every h > 0:
    -- `normalizedTestExcess Ω q h - C_d P * δ ≤ normalizedRieszExcess Ω σ (h^{-2})`
    have hpw : ∀ h : ℝ, 0 < h →
        normalizedTestExcess Ω q h - ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal) ≤
          normalizedRieszExcess Ω σ (h ^ (-2 : ℝ)) := by
      intro h hh
      set E : ℝ := h ^ (-2 : ℝ)
      have hE : 0 < E := Real.rpow_pos_of_pos hh _
      unfold normalizedRieszExcess
      by_cases htop : neumannRieszMean Ω σ E = ⊤
      · simp [htop]
      simp only [htop, ite_false]
      -- Since `w ≤ w_σ`, `neumannSpecTrace (dilateSet h⁻¹ Ω) q` is also finite!
      have hriesz := neumannRieszMean_eq_scaled Ω hσ hh
      set Iσ : ℝ≥0∞ := ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (σ * (1 - t) ^ (σ - 1)) * neumannCount (dilateSet h⁻¹ Ω) t
      have hIσ_fin : Iσ ≠ ⊤ := by
        intro hI
        apply htop
        rw [hriesz, hI, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hE σ)).ne']
      have htr_le_Iσ : neumannSpecTrace (dilateSet h⁻¹ Ω) q ≤ Iσ := by
        rw [neumannSpecTrace_testQOfWeight _ hw]
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw_le t ht)) zero_le
      have htr_fin : neumannSpecTrace (dilateSet h⁻¹ Ω) q ≠ ⊤ :=
        ne_top_of_le_ne_top hIσ_fin htr_le_Iσ
      unfold normalizedTestExcess
      simp only [htr_fin, ite_false, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      -- Split Iσ = neumannSpecTrace + ∫⁻ (w_σ - w) N(h⁻¹ Ω, t)
      set Idiff : ℝ≥0∞ := ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (σ * (1 - t) ^ (σ - 1) - w t) * neumannCount (dilateSet h⁻¹ Ω) t
      have hIσ_split : Iσ = neumannSpecTrace (dilateSet h⁻¹ Ω) q + Idiff := by
        rw [neumannSpecTrace_testQOfWeight _ hw]
        have hmeas_w : Measurable (fun t : ℝ => ENNReal.ofReal (w t) * neumannCount (dilateSet h⁻¹ Ω) t) := by
          refine hw.1.continuous.measurable.ennreal_ofReal.mul ?_
          have hmono : Monotone (neumannCount (dilateSet h⁻¹ Ω)) := by
            intro s₁ s₂ hs
            refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
            exact le_iSup_of_le W (le_iSup_of_le hfin (le_iSup_of_le (fun v hv =>
              (hW v hv).trans_le (mul_le_mul_of_nonneg_right hs (sq_nonneg _))) le_rfl))
          exact hmono.measurable
        rw [← lintegral_add_left hmeas_w]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [← add_mul, ← ENNReal.ofReal_add (hw.2.1 t) (sub_nonneg.mpr (hw_le t ht))]
        ring_nf
      have hIdiff_fin : Idiff ≠ ⊤ := by
        intro hI; apply hIσ_fin; rw [hIσ_split, hI, add_top]
      -- Lower bound Idiff via eq. (5.1) (`nie_lower_bound_scaled`)
      have hIdiff_ge :
          semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω) *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2)) -
            nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) ≤
          Idiff.toReal := by
        have h1 : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((σ * (1 - t) ^ (σ - 1) - w t) *
              (semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω) * t ^ ((d : ℝ) / 2) -
                nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω * t ^ (((d : ℝ) - 1) / 2)))) ≤
            Idiff := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht => ?_)
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hw_le t ht))]
          exact mul_le_mul_of_nonneg_left (nie_lower_bound_scaled hd hΩ hΩ_per hNie hh ht.1) zero_le
        have hint_1 : IntegrableOn (fun t : ℝ => (σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2))
            (Set.Ioo (0 : ℝ) 1) := by
          refine (hwσ_int.sub hw_int).mono'
            (((hwσ_int.sub hw_int).aestronglyMeasurable).mul
              (continuous_id.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          dsimp only [Pi.sub_apply]
          rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hw_le t ht)),
            Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          have hle1 : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
          nlinarith [sub_nonneg.mpr (hw_le t ht)]
        have hint_2 : IntegrableOn (fun t : ℝ => (σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d : ℝ) - 1) / 2))
            (Set.Ioo (0 : ℝ) 1) := by
          refine (hwσ_int.sub hw_int).mono'
            (((hwσ_int.sub hw_int).aestronglyMeasurable).mul
              (continuous_id.rpow_const fun _ => Or.inr (by
                have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  linarith
                linarith)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          dsimp only [Pi.sub_apply]
          rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hw_le t ht)),
            Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          have hexp : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          have hle1 : t ^ (((d : ℝ) - 1) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hexp
          nlinarith [sub_nonneg.mpr (hw_le t ht)]
        let F : ℝ → ℝ := fun t => (σ * (1 - t) ^ (σ - 1) - w t) *
          (semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω) * t ^ ((d : ℝ) / 2) -
            nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω * t ^ (((d : ℝ) - 1) / 2))
        have hF_int : IntegrableOn F (Set.Ioo (0 : ℝ) 1) := by
          have heq : F = fun t =>
              (semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω)) *
                ((σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2)) -
              (nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω) *
                ((σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d : ℝ) - 1) / 2)) := by
            ext t; dsimp only [F]; ring
          rw [heq]
          exact (hint_1.const_mul _).sub (hint_2.const_mul _)
        have hF_le : (∫ t in Set.Ioo (0 : ℝ) 1, F t) ≤ Idiff.toReal := by
          have hpos_int : (∫ t in Set.Ioo (0 : ℝ) 1, F t) ≤
              (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F t)).toReal := by
            have hmax_int : IntegrableOn (fun t => max (F t) 0) (Set.Ioo (0 : ℝ) 1) :=
              hF_int.pos_part
            have hle_max : (∫ t in Set.Ioo (0 : ℝ) 1, F t) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, max (F t) 0 :=
              integral_mono hF_int hmax_int fun t => le_max_left _ _
            have heq_ofR : (∫ t in Set.Ioo (0 : ℝ) 1, max (F t) 0) =
                (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F t)).toReal := by
              have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t => max (F t) 0 :=
                Eventually.of_forall fun t => le_max_right (F t) 0
              rw [integral_eq_lintegral_of_nonneg_ae hnn hmax_int.aestronglyMeasurable]
              congr 1
              refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
              rcases le_total (F t) 0 with hle | hge
              · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
              · rw [max_eq_left hge]
            linarith
          exact hpos_int.trans (ENNReal.toReal_mono hIdiff_fin h1)
        have hF_eval : (∫ t in Set.Ioo (0 : ℝ) 1, F t) =
            semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω) *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2)) -
            nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d : ℝ) - 1) / 2)) := by
          have heq : F = fun t =>
              (semiclassicalConst 0 d * vol (dilateSet h⁻¹ Ω)) *
                ((σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2)) -
              (nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω) *
                ((σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d : ℝ) - 1) / 2)) := by
            ext t; dsimp only [F]; ring
          rw [heq, integral_sub (hint_1.const_mul _) (hint_2.const_mul _),
            integral_const_mul, integral_const_mul]
        have htail_le : (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d : ℝ) - 1) / 2)) ≤
            ∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) := by
          refine setIntegral_mono_on hint_2 (hwσ_int.sub hw_int) measurableSet_Ioo fun t ht => ?_
          have hexp : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          have hle1 : t ^ (((d : ℝ) - 1) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hexp
          nlinarith [sub_nonneg.mpr (hw_le t ht)]
        have hcoeff_nn : 0 ≤ nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω :=
          mul_nonneg (mul_nonneg (nieRemainderConst_nonneg d) (Real.rpow_nonneg hh.le _)) ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left htail_le hcoeff_nn
        linarith
      -- Relate the two sides via exact scaling!
      have hR_toReal : (neumannRieszMean Ω σ E).toReal = E ^ σ * Iσ.toReal := by
        rw [hriesz, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hE.le σ)]
      have hIσ_toReal : Iσ.toReal = (neumannSpecTrace (dilateSet h⁻¹ Ω) q).toReal + Idiff.toReal := by
        rw [hIσ_split, ENNReal.toReal_add htr_fin hIdiff_fin]
      have hvol_eq : vol (dilateSet h⁻¹ Ω) = vol Ω * E ^ ((d : ℝ) / 2) := by
        rw [vol_dilateSet (inv_pos.mpr hh) Ω]
        have hp : h⁻¹ ^ d = E ^ ((d : ℝ) / 2) := by
          unfold E
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le]
          congr 1; ring
        rw [hp]; ring
      have hfactor : E ^ (-σ - ((d : ℝ) - 1) / 2) * E ^ σ = h ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_add hE]
        unfold E
        rw [← Real.rpow_mul hh.le]
        congr 1; ring
      have hweyl_scale : E ^ (-σ - ((d : ℝ) - 1) / 2) *
            (semiclassicalConst σ d * vol Ω * E ^ (σ + (d : ℝ) / 2)) =
          h ^ ((d : ℝ) - 1) * (semiclassicalConst σ d * vol (dilateSet h⁻¹ Ω)) := by
        rw [hvol_eq, Real.rpow_add hE]
        calc E ^ (-σ - ((d : ℝ) - 1) / 2) * (semiclassicalConst σ d * vol Ω * (E ^ σ * E ^ ((d : ℝ) / 2)))
            = (E ^ (-σ - ((d : ℝ) - 1) / 2) * E ^ σ) * (semiclassicalConst σ d * (vol Ω * E ^ ((d : ℝ) / 2))) := by ring
          _ = h ^ ((d : ℝ) - 1) * (semiclassicalConst σ d * (vol Ω * E ^ ((d : ℝ) / 2))) := by rw [hfactor]
      have hL_diff : semiclassicalConst σ d -
            ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, q (‖p‖ ^ 2)) =
          semiclassicalConst 0 d *
            ∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t) * t ^ ((d : ℝ) / 2) := by
        rw [semiclassicalConst_eq_layer hσ (by omega), integral_testQOfWeight (by omega) hw, ← mul_sub]
        congr 1
        have h1 : IntegrableOn (fun t : ℝ => (σ * (1 - t) ^ (σ - 1)) * t ^ ((d : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
          refine hwσ_int.mono' (hwσ_int.aestronglyMeasurable.mul
            (continuous_id.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hnn : 0 ≤ σ * (1 - t) ^ (σ - 1) := mul_nonneg hσ.le (Real.rpow_nonneg (by linarith [ht.2]) _)
          rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          have hle1 : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
          nlinarith
        have h2 : IntegrableOn (fun t : ℝ => w t * t ^ ((d : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
          refine hw_int.mono' (hw_int.aestronglyMeasurable.mul
            (continuous_id.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, Real.norm_of_nonneg (hw.2.1 t), Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
          have hle1 : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
          nlinarith [hw.2.1 t]
        rw [← integral_sub h1 h2]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      have hh_cancel : h ^ ((d : ℝ) - 1) * h ^ (-((d : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
      have hh_nn : 0 ≤ h ^ ((d : ℝ) - 1) := Real.rpow_nonneg hh.le _
      have hmul_diff := mul_le_mul_of_nonneg_left hIdiff_ge hh_nn
      have hstep : h ^ ((d : ℝ) - 1) * (Idiff.toReal -
            (semiclassicalConst σ d - (2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, q (‖p‖ ^ 2)) *
              vol (dilateSet h⁻¹ Ω)) ≥
          -(nieRemainderConst d * perReal Ω * δ) := by
        rw [hL_diff]
        have hmul_rew : h ^ ((d : ℝ) - 1) * (nieRemainderConst d * h ^ (-((d : ℝ) - 1)) * perReal Ω *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t))) =
            nieRemainderConst d * perReal Ω *
              (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) := by
          calc _ = (h ^ ((d : ℝ) - 1) * h ^ (-((d : ℝ) - 1))) *
                (nieRemainderConst d * perReal Ω *
                  (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t))) := by ring
            _ = _ := by rw [hh_cancel, one_mul]
        have hcoeff_nn : 0 ≤ nieRemainderConst d * perReal Ω :=
          mul_nonneg (nieRemainderConst_nonneg d) ENNReal.toReal_nonneg
        have hδ_le : nieRemainderConst d * perReal Ω *
            (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1) - w t)) ≤
            nieRemainderConst d * perReal Ω * δ :=
          mul_le_mul_of_nonneg_left hw_small.le hcoeff_nn
        rw [mul_sub] at hmul_diff
        rw [hmul_rew] at hmul_diff
        linarith
      have hrhs_eq : E ^ (-σ - ((d : ℝ) - 1) / 2) *
            ((neumannRieszMean Ω σ E).toReal - semiclassicalConst σ d * vol Ω * E ^ (σ + (d : ℝ) / 2)) =
          h ^ ((d : ℝ) - 1) * ((neumannSpecTrace (dilateSet h⁻¹ Ω) q).toReal + Idiff.toReal -
            semiclassicalConst σ d * vol (dilateSet h⁻¹ Ω)) := by
        rw [hR_toReal, hIσ_toReal, mul_sub, ← mul_assoc, hfactor, hweyl_scale]
        ring
      rw [hrhs_eq]
      linarith
    -- Step 2: Take `liminf` as `h → 0⁺` and apply Proposition 5.1 (`proposition_tests`)!
    have hprop := proposition_tests hd hΩ hΩ_per hBV hBG hq
    have htang_diff :
        (1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω -
          δ * ((1 / 4 : ℝ) * semiclassicalConst 0 (d - 1) * perReal Ω) ≤
        (perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) * ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) := by
      rw [semiclassicalConst_eq_layer hσ hd1, integral_testQOfWeight hd1 hw]
      have h1 : IntegrableOn (fun t : ℝ => (σ * (1 - t) ^ (σ - 1)) * t ^ (((d - 1 : ℕ) : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
        refine hwσ_int.mono' (hwσ_int.aestronglyMeasurable.mul
          (continuous_id.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ σ * (1 - t) ^ (σ - 1) := mul_nonneg hσ.le (Real.rpow_nonneg (by linarith [ht.2]) _)
        rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        have hle1 : t ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
        nlinarith
      have h2 : IntegrableOn (fun t : ℝ => w t * t ^ (((d - 1 : ℕ) : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) := by
        refine hw_int.mono' (hw_int.aestronglyMeasurable.mul
          (continuous_id.rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Real.norm_of_nonneg (hw.2.1 t), Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        have hle1 : t ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
        nlinarith [hw.2.1 t]
      have hdiff_le : (∫ t in Set.Ioo (0 : ℝ) 1, (σ * (1 - t) ^ (σ - 1)) * t ^ (((d - 1 : ℕ) : ℝ) / 2)) -
            (∫ t in Set.Ioo (0 : ℝ) 1, w t * t ^ (((d - 1 : ℕ) : ℝ) / 2)) ≤ δ := by
        rw [← integral_sub h1 h2]
        refine le_trans (setIntegral_mono_on (h1.sub h2) (hwσ_int.sub hw_int) measurableSet_Ioo fun t ht => ?_)
          hw_small.le
        dsimp only [Pi.sub_apply]
        have hle1 : t ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
        have : (σ * (1 - t) ^ (σ - 1)) * t ^ (((d - 1 : ℕ) : ℝ) / 2) - w t * t ^ (((d - 1 : ℕ) : ℝ) / 2) =
            (σ * (1 - t) ^ (σ - 1) - w t) * t ^ (((d - 1 : ℕ) : ℝ) / 2) := by ring
        rw [this]
        nlinarith [sub_nonneg.mpr (hw_le t ht)]
      have hcoeff_nn : 0 ≤ (1 / 4 : ℝ) * semiclassicalConst 0 (d - 1) * perReal Ω :=
        mul_nonneg (mul_nonneg (by positivity) (semiclassicalConst_nonneg _)) ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hdiff_le hcoeff_nn
      linarith
    have hlim_mono :
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h - ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤
        Filter.liminf (fun h : ℝ => normalizedRieszExcess Ω σ (h ^ (-2 : ℝ))) (𝓝[>] (0 : ℝ)) := by
      refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact hpw h hh
    -- Shift constant out of liminf on EReal by direct 3-case EReal analysis
    have hshift_liminf :
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) -
          ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal) ≤
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h - ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) := by
      set c : ℝ := nieRemainderConst d * perReal Ω * δ
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      induction a with
      | bot => exact bot_le
      | top => exact absurd ha not_top_lt
      | coe r =>
        have hlt : ((r + c : ℝ) : EReal) <
            Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
          generalize hL : Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) = L at ha ⊢
          induction L with
          | bot =>
            rw [sub_eq_add_neg, EReal.bot_add] at ha
            exact absurd ha not_lt_bot
          | top => exact EReal.coe_lt_top _
          | coe y =>
            rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at ha
            rw [EReal.coe_lt_coe_iff]
            linarith
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)] with h hh
        generalize hX : normalizedTestExcess Ω q h = X at hh ⊢
        induction X with
        | bot => exact absurd hh not_lt_bot
        | top =>
          rw [EReal.top_sub (EReal.coe_ne_top c)]
          exact le_top
        | coe y =>
          rw [EReal.coe_lt_coe_iff] at hh
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have hstep1 : ((((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω) - δ * C_err : ℝ) : EReal) ≤
        Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) -
          ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal) := by
      have hsub_eq : ((((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω) - δ * C_err : ℝ) : EReal) =
          ((((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω) -
              δ * ((1 / 4 : ℝ) * semiclassicalConst 0 (d - 1) * perReal Ω) : ℝ) : EReal) -
          ((nieRemainderConst d * perReal Ω * δ : ℝ) : EReal) := by
        rw [← EReal.coe_sub]; congr 1; dsimp only [C_err]; ring
      rw [hsub_eq]
      exact EReal.sub_le_sub ((EReal.coe_le_coe_iff.mpr htang_diff).trans hprop) le_rfl
    exact hstep1.trans (hshift_liminf.trans hlim_mono)
  -- Step 3: Send δ → 0⁺!
  have hlim_δ : Tendsto
      (fun δ : ℝ => ((((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω) - δ * C_err : ℝ) : EReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun δ : ℝ => δ * C_err) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.mul_const C_err
    simpa using tendsto_const_nhds.sub h1
  refine le_of_tendsto hlim_δ ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hδ_bound δ hδ

/-- **Theorem 1.1 (`main`), infinite-perimeter case**: When `Per(Ω) = ∞` and
`σ ≥ σ_d = 1/2 - 10⁻¹⁰ / (d log(2d))`, the normalized Riesz-mean excess has lower limit `+∞`,
directly from `[Nie, Corollary 1.2 (4)]`. -/
theorem theorem_main_infinite_perimeter {d : ℕ}
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_inf : perimeter Ω = ⊤)
    (hNieInf : NieInfinitePerimeterBound d)
    {σ : ℝ} (hσ : nieThreshold d ≤ σ) :
    Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop = (⊤ : EReal) :=
  hNieInf Ω hΩ hΩ_inf σ hσ

/-- Nie's threshold `σ_d` lies strictly below `1` for every `d ≥ 2`. -/
theorem nieThreshold_lt_one {d : ℕ} (hd : 2 ≤ d) : nieThreshold d < 1 := by
  unfold nieThreshold
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
  have hfrac : 0 < (10 : ℝ) ^ (-10 : ℤ) / ((d : ℝ) * Real.log (2 * (d : ℝ))) := by positivity
  linarith

/-- **Corollary 1.2 (`conj`, Conjecture 8.2 of Goel 2026)**: For every `d ≥ 2`, every open
set `Ω ⊂ ℝ^d` with `0 < |Ω| < ∞` (of finite or infinite perimeter), and every `σ ≥ 1`,
`liminf_{E → ∞} E^{-σ - (d-1)/2} (R_σ(Ω, E) - L_{σ, d} |Ω| E^{σ + d/2}) ≥ (1/4) L_{σ, d-1} Per(Ω)`
in `EReal` (with right side `+∞` when `Per(Ω) = ∞`). -/
theorem corollary_conj {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω)
    (hBV_of_fin : HasFinitePerimeter Ω → DeGiorgiBlowUpData Ω)
    (hBG : ResolventSpectralBackground hd hΩ)
    (hNie : NieCountingBound d)
    (hNieInf : NieInfinitePerimeterBound d)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal) ≤
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop := by
  by_cases hfin : HasFinitePerimeter Ω
  · have hpos : 0 < σ := by linarith
    have hmain := theorem_main_finite_perimeter hd hΩ hfin (hBV_of_fin hfin) hBG hNie hpos
    refine le_trans ?_ hmain
    have hper_eq : (perimeter Ω : EReal) = ((perReal Ω : ℝ) : EReal) := by
      unfold perReal
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hper_eq, ← EReal.coe_mul]
  · have htop : perimeter Ω = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
    have hσ_nie : nieThreshold d ≤ σ := le_trans (nieThreshold_lt_one hd).le hσ
    rw [theorem_main_infinite_perimeter hΩ htop hNieInf hσ_nie]
    exact le_top

end NeumannPerim
