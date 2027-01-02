-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Lemma 3.1 (Resolvent Comparison) and Variational Spectral Monotonicity

Proved completely from Lean's three standard axioms (zero external hypotheses):
1. Algebraic properties of `extendZero`, `restrictL2`, `X_vec`, `Y_vec`, `D_op`, `Pi_op`.
2. Concrete restriction `restrictH1 : H¹(ℝ^d) →L[ℂ] H¹(V)` preserving the `L²(V)` value
   and satisfying `‖restrictH1 u‖² = ‖D u‖² - ‖Y D u‖²`.
3. Variational formula for `neumannResolvent V = (1 + H_V)⁻¹`.
4. **Lemma 3.1 (`lemma_comparison`)**: For every open `V ⊂ ℝ^d` and every self-adjoint
   contraction `F` on `VecL2 d` (in particular `F = e^{ε Δ}`),
   `0 ≤ A_on ≤ T_on ≤ neumannResolvent V` on `L²(V)`.
5. Exact equivalence `neumannCount V t = resolventCount (neumannResolvent V) ((1 + t)⁻¹)`
   for `t > 0`, monotonicity `OpLe S T → resolventCount S μ ≤ resolventCount T μ`,
   and trace monotonicity `opSpecTrace T f ≤ neumannSpecTrace V q`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace NeumannPerim

/-! ## 1. Basic Hilbert-space identities for `extendZero`, `restrictL2`, `X_vec`, `Y_vec`, `D_op`, `Pi_op` -/

theorem restrictL2_comp_extendZero {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (f : L2Space V) :
    restrictL2 hV (extendZero hV f) = f := by
  apply ext_inner_left ℂ
  intro g
  unfold restrictL2
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (extendZero hV).inner_map_map g f

theorem restrictVec_comp_extendZeroVec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (v : H1Ambient V) :
    restrictVec hV (extendZeroVec hV v) = v := by
  apply ext_inner_left ℂ
  intro w
  unfold restrictVec
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (extendZeroVec hV).inner_map_map w v

theorem norm_restrictVec_eq_norm_X_vec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (v : VecL2 d) :
    ‖restrictVec hV v‖ = ‖X_vec hV v‖ := by
  unfold X_vec
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (extendZeroVec hV).norm_map]

theorem X_vec_adjoint {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    ContinuousLinearMap.adjoint (X_vec hV) = X_vec hV := by
  unfold X_vec restrictVec
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem X_vec_idem {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : VecL2 d) :
    X_vec hV (X_vec hV v) = X_vec hV v := by
  unfold X_vec
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [restrictVec_comp_extendZeroVec]

theorem Y_vec_adjoint {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    ContinuousLinearMap.adjoint (Y_vec hV) = Y_vec hV := by
  unfold Y_vec
  rw [map_sub, ContinuousLinearMap.adjoint_id, X_vec_adjoint]

theorem Y_vec_apply {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : VecL2 d) :
    Y_vec hV v = v - X_vec hV v := rfl

theorem Y_vec_idem {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : VecL2 d) :
    Y_vec hV (Y_vec hV v) = Y_vec hV v := by
  rw [Y_vec_apply, Y_vec_apply, map_sub, X_vec_idem]
  abel

theorem inner_X_vec_Y_vec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v w : VecL2 d) :
    ⟪X_vec hV v, Y_vec hV w⟫_ℂ = 0 := by
  conv_lhs => rw [← X_vec_adjoint hV]
  rw [ContinuousLinearMap.adjoint_inner_left, Y_vec_apply, map_sub, X_vec_idem, sub_self,
    inner_zero_right]

theorem norm_sq_eq_X_vec_add_Y_vec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : VecL2 d) :
    ‖v‖ ^ 2 = ‖X_vec hV v‖ ^ 2 + ‖Y_vec hV v‖ ^ 2 := by
  have hv : v = X_vec hV v + Y_vec hV v := by
    rw [Y_vec_apply]; abel
  conv_lhs => rw [hv]
  rw [norm_add_sq (𝕜 := ℂ), inner_X_vec_Y_vec, map_zero, mul_zero, add_zero]

theorem D_op_inner {d : ℕ} (u v : H1Space (Set.univ : Set (Euc d))) :
    ⟪D_op d u, D_op d v⟫_ℂ = ⟪u, v⟫_ℂ := rfl

theorem D_op_norm {d : ℕ} (u : H1Space (Set.univ : Set (Euc d))) :
    ‖D_op d u‖ = ‖u‖ := rfl

theorem D_op_adjoint_comp_D_op {d : ℕ} (u : H1Space (Set.univ : Set (Euc d))) :
    ContinuousLinearMap.adjoint (D_op d) (D_op d u) = u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Pi_op_adjoint {d : ℕ} : ContinuousLinearMap.adjoint (Pi_op d) = Pi_op d := by
  unfold Pi_op
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem Pi_op_idem {d : ℕ} (v : VecL2 d) : Pi_op d (Pi_op d v) = Pi_op d v := by
  unfold Pi_op
  simp only [ContinuousLinearMap.comp_apply]
  rw [D_op_adjoint_comp_D_op]

theorem id_sub_Pi_op_apply {d : ℕ} (v : VecL2 d) :
    (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v = v - Pi_op d v := rfl

theorem norm_sub_Pi_op_le {d : ℕ} (v : VecL2 d) :
    ‖(ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v‖ ≤ ‖v‖ := by
  have horth : ⟪Pi_op d v, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v⟫_ℂ = 0 := by
    calc ⟪Pi_op d v, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint (Pi_op d) v,
            (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v⟫_ℂ := by rw [Pi_op_adjoint]
      _ = ⟪v, Pi_op d ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = 0 := by rw [id_sub_Pi_op_apply, map_sub, Pi_op_idem, sub_self, inner_zero_right]
  have hsum : ‖v‖ ^ 2 = ‖Pi_op d v‖ ^ 2 + ‖(ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v‖ ^ 2 := by
    have hv : v = Pi_op d v + (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v := by
      rw [id_sub_Pi_op_apply]; abel
    conv_lhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖Pi_op d v‖, norm_nonneg v,
    norm_nonneg ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) v)]

theorem norm_Y_vec_le {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : VecL2 d) :
    ‖Y_vec hV v‖ ≤ ‖v‖ := by
  have hsum := norm_sq_eq_X_vec_add_Y_vec hV v
  nlinarith [sq_nonneg ‖X_vec hV v‖, norm_nonneg v, norm_nonneg (Y_vec hV v)]

/-! ## 2. Concrete restriction `restrictH1 : H¹(ℝ^d) → H¹(V)` -/

theorem restrictVec_apply_coord {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (v : VecL2 d) (k : Fin (d + 1)) :
    (restrictVec hV v) k = restrictL2 hV (v k) := by
  apply ext_inner_left ℂ
  intro g
  let w : H1Ambient V := WithLp.toLp 2 (fun j => if j = k then g else 0)
  have h1 : ⟪g, (restrictVec hV v) k⟫_ℂ = ⟪w, restrictVec hV v⟫_ℂ := by
    rw [PiLp.inner_apply]
    have : ∀ j : Fin (d + 1), ⟪w j, (restrictVec hV v) j⟫_ℂ =
        if j = k then ⟪g, (restrictVec hV v) k⟫_ℂ else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [w]
      · simp [w, hjk]
    simp [this]
  have h2 : ⟪w, restrictVec hV v⟫_ℂ = ⟪extendZeroVec hV w, v⟫_ℂ := by
    unfold restrictVec
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have h3 : ⟪extendZeroVec hV w, v⟫_ℂ = ⟪extendZero hV g, v k⟫_ℂ := by
    rw [PiLp.inner_apply]
    have : ∀ j : Fin (d + 1), ⟪(extendZeroVec hV w) j, v j⟫_ℂ =
        if j = k then ⟪extendZero hV g, v k⟫_ℂ else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [extendZeroVec, w]
      · simp [extendZeroVec, w, hjk]
    simp [this]
  have h4 : ⟪extendZero hV g, v k⟫_ℂ = ⟪g, restrictL2 hV (v k)⟫_ℂ := by
    unfold restrictL2
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h1, h2, h3, h4]

private theorem extendZero_toLp_of_tsupport_subset {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    {ψ : Euc d → ℂ} (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ V) :
    extendZero hV ((memLp_of_continuous_hasCompactSupport (U := V) hcont hsupp).toLp ψ) =
      (memLp_of_continuous_hasCompactSupport (U := Set.univ) hcont hsupp).toLp ψ := by
  change (memLp_extendZero hV _).toLp _ = _
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  rw [Measure.restrict_univ]
  have hae : ∀ᵐ x ∂(volume.restrict V),
      ((memLp_of_continuous_hasCompactSupport (U := V) hcont hsupp).toLp ψ : Euc d → ℂ) x = ψ x :=
    MemLp.coeFn_toLp _
  rw [ae_restrict_iff' hV] at hae
  filter_upwards [hae] with x hx
  by_cases hxV : x ∈ V
  · simp [Set.indicator_of_mem hxV, hx hxV]
  · have hzero : ψ x = 0 := by
      by_contra hne
      exact hxV (hsub (subset_tsupport ψ hne))
    simp [Set.indicator_of_notMem hxV, hzero]

theorem restrictVec_mem_H1Submodule {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (u : H1Space (Set.univ : Set (Euc d))) :
    restrictVec hV (D_op d u) ∈ H1Submodule V := by
  unfold H1Submodule
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  intro i φ hφ
  have hφ_univ : IsSmoothCompactTest (Set.univ : Set (Euc d)) φ :=
    ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hu : weakGradFunctional Set.univ i φ hφ_univ (D_op d u) = 0 := by
    have hmem := u.2
    unfold H1Submodule at hmem
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    exact hmem i φ hφ_univ
  have hsub_deriv : tsupport (fun x => star (partialDerivC i φ x)) ⊆ V := by
    refine Subset.trans ?_ hφ.2.2
    have h1 : tsupport (fun x => star (partialDerivC i φ x)) ⊆ tsupport (partialDerivC i φ) :=
      tsupport_comp_subset (g := star) (star_zero ℂ) (partialDerivC i φ)
    have h2 : tsupport (partialDerivC i φ) ⊆ tsupport (fderiv ℝ φ) :=
      tsupport_comp_subset (g := fun L : Euc d →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (by simp) (fderiv ℝ φ)
    exact h1.trans (h2.trans (tsupport_fderiv_subset ℝ))
  have hsub_phi : tsupport (fun x => star (φ x)) ⊆ V :=
    (tsupport_comp_subset (g := star) (star_zero ℂ) φ).trans hφ.2.2
  have heq0 : extendZero hV ((memLp_star_partialDerivC (i := i) hφ).toLp _) =
      (memLp_star_partialDerivC (i := i) hφ_univ).toLp _ :=
    extendZero_toLp_of_tsupport_subset hV
      (continuous_star.comp ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const))
      (HasCompactSupport.comp_left
        (g := fun L : Euc d →L[ℝ] ℂ => star (L (EuclideanSpace.single i 1)))
        (hφ.2.1.fderiv ℝ) (by simp))
      hsub_deriv
  have heq1 : extendZero hV ((memLp_star_test hφ).toLp _) =
      (memLp_star_test hφ_univ).toLp _ :=
    extendZero_toLp_of_tsupport_subset hV
      (continuous_star.comp hφ.1.continuous)
      (HasCompactSupport.comp_left (g := star) hφ.2.1 (star_zero ℂ))
      hsub_phi
  have hwg : ∀ (W : Set (Euc d)) (hφW : IsSmoothCompactTest W φ) (v : H1Ambient W),
      weakGradFunctional W i φ hφW v =
        ⟪(memLp_star_partialDerivC (i := i) hφW).toLp _, v 0⟫_ℂ +
        ⟪(memLp_star_test hφW).toLp _, v i.succ⟫_ℂ := fun _ _ _ => rfl
  rw [hwg] at hu ⊢
  rw [restrictVec_apply_coord hV, restrictVec_apply_coord hV]
  unfold restrictL2
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪extendZero hV _, (D_op d u) 0⟫_ℂ + ⟪extendZero hV _, (D_op d u) i.succ⟫_ℂ = 0
  rw [heq0, heq1]
  exact hu

/-- Concrete restriction `H¹(ℝ^d) → H¹(V)` for any measurable `V ⊂ ℝ^d`. -/
def restrictH1 {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (u : H1Space (Set.univ : Set (Euc d))) : H1Space V :=
  ⟨restrictVec hV (D_op d u), restrictVec_mem_H1Submodule hV u⟩

theorem h1ToL2_restrictH1 {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (u : H1Space (Set.univ : Set (Euc d))) :
    h1ToL2 V (restrictH1 hV u) = restrictL2 hV (h1ToL2 Set.univ u) := by
  unfold h1ToL2 restrictH1
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, PiLp.proj_apply]
  exact restrictVec_apply_coord hV (D_op d u) 0

theorem norm_sq_restrictH1 {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    (u : H1Space (Set.univ : Set (Euc d))) :
    ‖restrictH1 hV u‖ ^ 2 = ‖D_op d u‖ ^ 2 - ‖Y_vec hV (D_op d u)‖ ^ 2 := by
  have h1 : ‖restrictH1 hV u‖ = ‖X_vec hV (D_op d u)‖ := by
    change ‖restrictVec hV (D_op d u)‖ = _
    exact norm_restrictVec_eq_norm_X_vec hV (D_op d u)
  rw [h1]
  linarith [norm_sq_eq_X_vec_add_Y_vec hV (D_op d u)]

/-! ## 3. Variational formula for `neumannResolvent V` and Lemma 3.1 (`comparison`) -/

/-- Exact variational lower bound for the concrete Neumann resolvent `(1 + H_V)⁻¹`:
`2 Re ⟨f, ι_V v⟩ - ‖v‖_{H¹(V)}² ≤ Re ⟨f, (1 + H_V)⁻¹ f⟩` for all `f ∈ L²(V)` and `v ∈ H¹(V)`. -/
theorem neumannResolvent_variational_le {d : ℕ} (V : Set (Euc d))
    (f : L2Space V) (v : H1Space V) :
    2 * RCLike.re ⟪f, h1ToL2 V v⟫_ℂ - ‖v‖ ^ 2 ≤
      RCLike.re ⟪f, neumannResolvent V f⟫_ℂ := by
  set u := ContinuousLinearMap.adjoint (h1ToL2 V) f
  have hres : RCLike.re ⟪f, neumannResolvent V f⟫_ℂ = ‖u‖ ^ 2 := by
    unfold neumannResolvent
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    change RCLike.re ⟪u, u⟫_ℂ = ‖u‖ ^ 2
    rw [inner_self_eq_norm_sq]
  have hcross : RCLike.re ⟪f, h1ToL2 V v⟫_ℂ = RCLike.re ⟪u, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
  have hsq : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ)] at hsq
  have hsymm : RCLike.re ⟪v, u⟫_ℂ = RCLike.re ⟪u, v⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [hres, hcross]
  linarith

/-- `0 ≤ C_on hV F ≤ I` whenever `F` is a self-adjoint contraction. -/
theorem C_on_pos {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V)
    {F : VecL2 d →L[ℂ] VecL2 d} (hF : IsSelfAdjointContraction F) (w : VecL2 d) :
    0 ≤ RCLike.re ⟪w, C_on hV F w⟫_ℂ := by
  have hC_app : C_on hV F w =
      w - F (Y_vec hV ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w)))) := rfl
  rw [hC_app, inner_sub_right, map_sub, inner_self_eq_norm_sq]
  have hproj : ⟪w, F (Y_vec hV ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
      (Y_vec hV (F w))))⟫_ℂ =
      ⟪(ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w)),
       (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w))⟫_ℂ := by
    have h1 : ⟪w, F (Y_vec hV ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
        (Y_vec hV (F w))))⟫_ℂ =
        ⟪Y_vec hV (F w), (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hF.1,
        ← ContinuousLinearMap.adjoint_inner_left, Y_vec_adjoint]
    rw [h1]
    have hidem : (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
        ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w))) =
        (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w)) := by
      rw [id_sub_Pi_op_apply, id_sub_Pi_op_apply, map_sub, Pi_op_idem]
      abel
    have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) =
        ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d := by
      rw [map_sub, ContinuousLinearMap.adjoint_id, Pi_op_adjoint]
    conv_lhs => rw [← hidem]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  rw [hproj, inner_self_eq_norm_sq]
  have hle1 : ‖(ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w))‖ ≤ ‖Y_vec hV (F w)‖ :=
    norm_sub_Pi_op_le _
  have hle2 : ‖Y_vec hV (F w)‖ ≤ ‖F w‖ := norm_Y_vec_le hV _
  have hle3 : ‖F w‖ ≤ ‖w‖ := by
    calc ‖F w‖ ≤ ‖F‖ * ‖w‖ := F.le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hF.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hle : ‖(ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w))‖ ≤ ‖w‖ :=
    hle1.trans (hle2.trans hle3)
  nlinarith [norm_nonneg w,
    norm_nonneg ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hV (F w)))]

/-- **Lemma 3.1 (`comparison`)**: For every open set `V ⊂ ℝ^d` and every self-adjoint
contraction `F` on `VecL2 d` (in particular the heat flow `F = e^{ε Δ}` for `ε > 0`),
`0 ≤ A ≤ T ≤ (1 + H_V)⁻¹` on `L²(V)`. Proved with zero external hypotheses. -/
theorem lemma_comparison {d : ℕ} {V : Set (Euc d)} (hV : IsOpen V)
    {F : VecL2 d →L[ℂ] VecL2 d} (hF : IsSelfAdjointContraction F) :
    OpLe 0 (A_on hV.measurableSet) ∧
    OpLe (A_on hV.measurableSet) (T_on hV.measurableSet F) ∧
    OpLe (T_on hV.measurableSet F) (neumannResolvent V) := by
  have hm := hV.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · -- 0 ≤ A_on
    intro f
    change RCLike.re ⟪f, (0 : L2Space V)⟫_ℂ ≤ RCLike.re ⟪f, A_on hm f⟫_ℂ
    rw [inner_zero_right, map_zero]
    unfold A_on freeResolvent neumannResolvent
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    unfold restrictL2
    rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
      ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    exact sq_nonneg _
  · -- A_on ≤ T_on = A_on + S_on
    intro f
    have hT_app : T_on hm F f = A_on hm f + S_on hm F f := rfl
    rw [hT_app, inner_add_right, map_add]
    have hS : 0 ≤ RCLike.re ⟪f, S_on hm F f⟫_ℂ := by
      have hS_app : S_on hm F f =
          (4 : ℂ) • ContinuousLinearMap.adjoint (B_on hm F) (C_on hm F (B_on hm F f)) := rfl
      rw [hS_app, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
      have hre : RCLike.re ((4 : ℂ) * ⟪B_on hm F f, C_on hm F (B_on hm F f)⟫_ℂ) =
          4 * RCLike.re ⟪B_on hm F f, C_on hm F (B_on hm F f)⟫_ℂ := by
        simp
      rw [hre]
      linarith [C_on_pos hm hF (B_on hm F f)]
    linarith
  · -- T_on ≤ neumannResolvent V (the core variational inequality of Lemma 3.1)
    intro f
    set f0 : L2Full d := extendZero hm f
    set bf : VecL2 d := B_on hm F f
    set g : VecL2 d := (2 : ℂ) • Y_vec hm (F bf)
    set u0 : H1Space (Set.univ : Set (Euc d)) := ContinuousLinearMap.adjoint (h1ToL2 Set.univ) f0
    set u : H1Space (Set.univ : Set (Euc d)) := u0 + ContinuousLinearMap.adjoint (D_op d) g
    -- Step 1: apply variational formula to v = restrictH1 hm u
    have hvar := neumannResolvent_variational_le V f (restrictH1 hm u)
    rw [h1ToL2_restrictH1, norm_sq_restrictH1] at hvar
    have hinner_f : ⟪f, restrictL2 hm (h1ToL2 Set.univ u)⟫_ℂ = ⟪f0, h1ToL2 Set.univ u⟫_ℂ := by
      unfold restrictL2
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hinner_f] at hvar
    -- Step 2: ‖Y D u‖² ≥ 2 Re ⟨g, D u⟩ - ‖g‖² since Y g = g
    have hYg : Y_vec hm g = g := by
      simp only [g, map_smul, Y_vec_idem]
    have hY_sq : 2 * RCLike.re ⟪g, D_op d u⟫_ℂ - ‖g‖ ^ 2 ≤ ‖Y_vec hm (D_op d u)‖ ^ 2 := by
      have h0 : 0 ≤ ‖Y_vec hm (D_op d u) - g‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq (𝕜 := ℂ)] at h0
      have hcross : ⟪Y_vec hm (D_op d u), g⟫_ℂ = ⟪D_op d u, g⟫_ℂ := by
        conv_lhs => rw [← Y_vec_adjoint hm]
        rw [ContinuousLinearMap.adjoint_inner_left, hYg]
      have hsymm : RCLike.re ⟪D_op d u, g⟫_ℂ = RCLike.re ⟪g, D_op d u⟫_ℂ := by
        rw [← inner_conj_symm, RCLike.conj_re]
      rw [hcross, hsymm] at h0
      linarith
    -- Step 3: 2 Re ⟨f0, ι u⟩ + 2 Re ⟨g, D u⟩ - ‖D u‖² = ‖u‖²
    have hquad : 2 * RCLike.re ⟪f0, h1ToL2 Set.univ u⟫_ℂ + 2 * RCLike.re ⟪g, D_op d u⟫_ℂ -
        ‖D_op d u‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : ⟪f0, h1ToL2 Set.univ u⟫_ℂ = ⟪u0, u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
      have h2 : ⟪g, D_op d u⟫_ℂ = ⟪ContinuousLinearMap.adjoint (D_op d) g, u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
      have hsum : ⟪f0, h1ToL2 Set.univ u⟫_ℂ + ⟪g, D_op d u⟫_ℂ = ⟪u, u⟫_ℂ := by
        rw [h1, h2, ← inner_add_left]
      have hre : RCLike.re ⟪f0, h1ToL2 Set.univ u⟫_ℂ + RCLike.re ⟪g, D_op d u⟫_ℂ = ‖u‖ ^ 2 := by
        rw [← map_add, hsum, inner_self_eq_norm_sq]
      rw [D_op_norm]
      linarith
    -- Step 4: expand ‖u‖² - ‖g‖² = Re ⟨f, A f⟩ + 2 Re ⟨g, J f⟩ - Re ⟨g, (I - Π) g⟩
    have hexpand : ‖u‖ ^ 2 - ‖g‖ ^ 2 =
        RCLike.re ⟪f, A_on hm f⟫_ℂ + 2 * RCLike.re ⟪g, J_on hm f⟫_ℂ -
          RCLike.re ⟪g, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) g⟫_ℂ := by
      have hu_sq : ‖u‖ ^ 2 = ‖u0‖ ^ 2 + 2 * RCLike.re ⟪u0, ContinuousLinearMap.adjoint (D_op d) g⟫_ℂ +
          ‖ContinuousLinearMap.adjoint (D_op d) g‖ ^ 2 := norm_add_sq (𝕜 := ℂ) u0 _
      have hA_eq : RCLike.re ⟪f, A_on hm f⟫_ℂ = ‖u0‖ ^ 2 := by
        unfold A_on freeResolvent neumannResolvent
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        unfold restrictL2
        rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left]
        change RCLike.re ⟪u0, u0⟫_ℂ = ‖u0‖ ^ 2
        rw [inner_self_eq_norm_sq]
      have hJ_eq : RCLike.re ⟪u0, ContinuousLinearMap.adjoint (D_op d) g⟫_ℂ =
          RCLike.re ⟪g, J_on hm f⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        have h1 : ⟪D_op d u0, g⟫_ℂ = ⟪Y_vec hm (D_op d u0), g⟫_ℂ := by
          conv_rhs => rw [← Y_vec_adjoint hm]
          rw [ContinuousLinearMap.adjoint_inner_left, hYg]
        rw [h1, ← inner_conj_symm, RCLike.conj_re]
        rfl
      have hPi_eq : ‖ContinuousLinearMap.adjoint (D_op d) g‖ ^ 2 = RCLike.re ⟪g, Pi_op d g⟫_ℂ := by
        unfold Pi_op
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      have hI_Pi : RCLike.re ⟪g, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) g⟫_ℂ =
          ‖g‖ ^ 2 - RCLike.re ⟪g, Pi_op d g⟫_ℂ := by
        rw [id_sub_Pi_op_apply, inner_sub_right, map_sub, inner_self_eq_norm_sq]
      linarith
    -- Step 5: substitute g = 2 Y F B f to obtain Re ⟨f, S f⟩
    have hS_eq : 2 * RCLike.re ⟪g, J_on hm f⟫_ℂ -
        RCLike.re ⟪g, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) g⟫_ℂ =
        RCLike.re ⟪f, S_on hm F f⟫_ℂ := by
      have h1 : ⟪g, J_on hm f⟫_ℂ = (2 : ℂ) * ⟪bf, bf⟫_ℂ := by
        simp only [g, inner_smul_left, starRingEnd_apply, star_ofNat]
        conv_lhs => rw [← Y_vec_adjoint hm]
        rw [ContinuousLinearMap.adjoint_inner_left]
        conv_lhs => rw [← hF.1]
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hYJ : Y_vec hm (J_on hm f) = J_on hm f := by
          unfold J_on; simp only [ContinuousLinearMap.comp_apply, Y_vec_idem]
        rw [hYJ]
        rfl
      have h2 : ⟪g, (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) g⟫_ℂ =
          (4 : ℂ) * ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
            (Y_vec hm (F bf))))⟫_ℂ := by
        have hstep : ⟪Y_vec hm (F bf), (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf))⟫_ℂ =
            ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf))))⟫_ℂ := by
          calc ⟪Y_vec hm (F bf), (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf))⟫_ℂ
              = ⟪ContinuousLinearMap.adjoint (Y_vec hm) (F bf),
                  (ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf))⟫_ℂ := by
                rw [Y_vec_adjoint]
            _ = ⟪F bf, Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf)))⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_left _ _ _
            _ = ⟪ContinuousLinearMap.adjoint F bf,
                  Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf)))⟫_ℂ := by
                rw [hF.1]
            _ = ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf))))⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_left _ _ _
        simp only [g, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_ofNat]
        rw [hstep]
        ring
      have hS_rhs : ⟪f, S_on hm F f⟫_ℂ =
          (4 : ℂ) * (⟪bf, bf⟫_ℂ -
            ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
              (Y_vec hm (F bf))))⟫_ℂ) := by
        have hS_app : S_on hm F f =
            (4 : ℂ) • ContinuousLinearMap.adjoint (B_on hm F) (C_on hm F bf) := rfl
        have hC_app : C_on hm F bf =
            bf - F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d) (Y_vec hm (F bf)))) := rfl
        rw [hS_app, hC_app, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          inner_sub_right]
      have hre1 : RCLike.re ((2 : ℂ) * ⟪bf, bf⟫_ℂ) = 2 * RCLike.re ⟪bf, bf⟫_ℂ := by simp
      have hre2 : RCLike.re ((4 : ℂ) * ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
          (Y_vec hm (F bf))))⟫_ℂ) =
          4 * RCLike.re ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
            (Y_vec hm (F bf))))⟫_ℂ := by simp
      have hreS : RCLike.re ⟪f, S_on hm F f⟫_ℂ =
          4 * (RCLike.re ⟪bf, bf⟫_ℂ -
            RCLike.re ⟪bf, F (Y_vec hm ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d)
              (Y_vec hm (F bf))))⟫_ℂ) := by
        rw [hS_rhs]; simp
      rw [h1, h2, hre1, hre2, hreS]
      ring
    -- Combine Steps 1–5
    have hT_eq : RCLike.re ⟪f, T_on hm F f⟫_ℂ =
        RCLike.re ⟪f, A_on hm f⟫_ℂ + RCLike.re ⟪f, S_on hm F f⟫_ℂ := by
      have hT_app : T_on hm F f = A_on hm f + S_on hm F f := rfl
      rw [hT_app, inner_add_right, map_add]
    linarith

/-! ## 4. Exact equivalence `neumannCount V t = resolventCount (neumannResolvent V) ((1 + t)⁻¹)` -/

theorem h1_norm_sq_eq {d : ℕ} (U : Set (Euc d)) (v : H1Space U) :
    ‖v‖ ^ 2 = ‖h1ToL2 U v‖ ^ 2 + ∑ i : Fin d, ‖(v.1 : H1Ambient U) i.succ‖ ^ 2 := by
  change ‖(v.1 : H1Ambient U)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  rfl

/-- Exact variational equivalence between the Neumann spectral count `N(U, t)` and the
resolvent spectral count `rank 1_{((1+t)⁻¹, ∞)}((1 + H_U)⁻¹)` for every `t > 0`. -/
theorem neumannCount_eq_resolventCount {d : ℕ} (U : Set (Euc d)) {t : ℝ} (ht : 0 < t) :
    neumannCount U t = resolventCount (neumannResolvent U) ((1 + t)⁻¹) := by
  have h1t : 0 < 1 + t := by linarith
  apply le_antisymm
  · refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
    have hinj : Function.Injective ((h1ToL2 U).toLinearMap.domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      have hlt := hW v hne
      have h0 : ‖(v.1.1 : H1Ambient U) 0‖ = 0 := by
        change ‖h1ToL2 U v.1‖ = 0
        rw [show h1ToL2 U v.1 = 0 from hv, norm_zero]
      rw [h0] at hlt
      have hnn : 0 ≤ ∑ i : Fin d, ‖(v.1.1 : H1Ambient U) i.succ‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    let W' : Submodule ℂ (L2Space U) := W.map (h1ToL2 U).toLinearMap
    have hfin' : FiniteDimensional ℂ W' := Module.Finite.map W (h1ToL2 U).toLinearMap
    have hW'_eq : W' = LinearMap.range ((h1ToL2 U).toLinearMap.domRestrict W) := by
      ext y; simp [W', Submodule.mem_map]
    have hrank : Module.finrank ℂ W' = Module.finrank ℂ W := by
      rw [hW'_eq]; exact LinearMap.finrank_range_of_inj hinj
    have hW' : ∀ f : W', f ≠ 0 →
        (1 + t)⁻¹ * ‖(f : L2Space U)‖ ^ 2 < RCLike.re ⟪(f : L2Space U), neumannResolvent U (f : L2Space U)⟫_ℂ := by
      rintro ⟨f, hf⟩ hne
      rcases Submodule.mem_map.mp hf with ⟨v, hvW, rfl⟩
      have hv_ne : (⟨v, hvW⟩ : W) ≠ 0 := by
        intro h
        apply hne
        apply Subtype.ext
        have hv0 : v = 0 := congrArg Subtype.val h
        simp [hv0]
      have hlt := hW ⟨v, hvW⟩ hv_ne
      change (∑ i : Fin d, ‖(v.1 : H1Ambient U) i.succ‖ ^ 2) < t * ‖h1ToL2 U v‖ ^ 2 at hlt
      have hv_sq : ‖v‖ ^ 2 < (1 + t) * ‖h1ToL2 U v‖ ^ 2 := by
        have hns := h1_norm_sq_eq U v
        linarith
      have hfv_pos : 0 < ‖h1ToL2 U v‖ ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin d, ‖(v.1 : H1Ambient U) i.succ‖ ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        have : 0 < t * ‖h1ToL2 U v‖ ^ 2 := lt_of_le_of_lt hnn hlt
        nlinarith
      have hv_pos : 0 < ‖v‖ ^ 2 := by
        have hns := h1_norm_sq_eq U v
        have hnn : 0 ≤ ∑ i : Fin d, ‖(v.1 : H1Ambient U) i.succ‖ ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      set u := ContinuousLinearMap.adjoint (h1ToL2 U) (h1ToL2 U v)
      have hcs : ‖h1ToL2 U v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
        have h1 : (‖h1ToL2 U v‖ ^ 2 : ℝ) = RCLike.re ⟪u, v⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
        rw [h1]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm u v)
      have hres : RCLike.re ⟪h1ToL2 U v, neumannResolvent U (h1ToL2 U v)⟫_ℂ = ‖u‖ ^ 2 := by
        unfold neumannResolvent
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      change (1 + t)⁻¹ * ‖h1ToL2 U v‖ ^ 2 < RCLike.re ⟪h1ToL2 U v, neumannResolvent U (h1ToL2 U v)⟫_ℂ
      rw [hres]
      have hsq : (‖h1ToL2 U v‖ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have := mul_self_le_mul_self (sq_nonneg _) hcs
        linarith
      have hgoal : (1 + t)⁻¹ * ‖h1ToL2 U v‖ ^ 2 * ‖v‖ ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        calc (1 + t)⁻¹ * ‖h1ToL2 U v‖ ^ 2 * ‖v‖ ^ 2
            < (1 + t)⁻¹ * ‖h1ToL2 U v‖ ^ 2 * ((1 + t) * ‖h1ToL2 U v‖ ^ 2) := by
              gcongr
          _ = (‖h1ToL2 U v‖ ^ 2) ^ 2 := by field_simp [h1t.ne']
          _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := hsq
      exact lt_of_mul_lt_mul_right hgoal hv_pos.le
    rw [← hrank]
    exact le_iSup_of_le W' (le_iSup_of_le hfin' (le_iSup_of_le hW' le_rfl))
  · refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
    let adj := ContinuousLinearMap.adjoint (h1ToL2 U)
    have hinj : Function.Injective (adj.toLinearMap.domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      by_contra hne
      have hlt := hW f hne
      have hres : RCLike.re ⟪(f : L2Space U), neumannResolvent U (f : L2Space U)⟫_ℂ = ‖adj f‖ ^ 2 := by
        unfold neumannResolvent
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      rw [hres, show adj f = 0 from hf, norm_zero] at hlt
      have hnn : 0 ≤ (1 + t)⁻¹ * ‖(f : L2Space U)‖ ^ 2 := by positivity
      linarith
    let W' : Submodule ℂ (H1Space U) := W.map adj.toLinearMap
    have hfin' : FiniteDimensional ℂ W' := Module.Finite.map W adj.toLinearMap
    have hW'_eq : W' = LinearMap.range (adj.toLinearMap.domRestrict W) := by
      ext y; simp [W', Submodule.mem_map]
    have hrank : Module.finrank ℂ W' = Module.finrank ℂ W := by
      rw [hW'_eq]; exact LinearMap.finrank_range_of_inj hinj
    have hW' : ∀ v : W', v ≠ 0 →
        (∑ i : Fin d, ‖((v : H1Space U).1 : H1Ambient U) i.succ‖ ^ 2) <
          t * ‖((v : H1Space U).1 : H1Ambient U) 0‖ ^ 2 := by
      rintro ⟨v, hv⟩ hne
      rcases Submodule.mem_map.mp hv with ⟨f, hfW, rfl⟩
      have hf_ne : (⟨f, hfW⟩ : W) ≠ 0 := by
        intro h
        apply hne
        apply Subtype.ext
        have hf0 : f = 0 := congrArg Subtype.val h
        simp [hf0]
      have hlt := hW ⟨f, hfW⟩ hf_ne
      have hres : RCLike.re ⟪f, neumannResolvent U f⟫_ℂ = ‖adj f‖ ^ 2 := by
        unfold neumannResolvent
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          inner_self_eq_norm_sq]
      rw [hres] at hlt
      have hpos : 0 < ‖adj f‖ ^ 2 := lt_of_le_of_lt (by positivity) hlt
      have hcs : ‖adj f‖ ^ 2 ≤ ‖f‖ * ‖h1ToL2 U (adj f)‖ := by
        have h1 : (‖adj f‖ ^ 2 : ℝ) = RCLike.re ⟪f, h1ToL2 U (adj f)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
        rw [h1]
        exact (RCLike.re_le_norm _).trans (norm_inner_le_norm f _)
      have hsq : (‖adj f‖ ^ 2) ^ 2 ≤ ‖f‖ ^ 2 * ‖h1ToL2 U (adj f)‖ ^ 2 := by
        have := mul_self_le_mul_self (sq_nonneg _) hcs
        linarith
      have hf_lt : ‖f‖ ^ 2 < (1 + t) * ‖adj f‖ ^ 2 := by
        have := mul_lt_mul_of_pos_left hlt h1t
        rwa [← mul_assoc, mul_inv_cancel₀ h1t.ne', one_mul] at this
      have hbound : ‖adj f‖ ^ 2 < (1 + t) * ‖h1ToL2 U (adj f)‖ ^ 2 := by
        have hmul : (‖adj f‖ ^ 2) ^ 2 < (1 + t) * ‖adj f‖ ^ 2 * ‖h1ToL2 U (adj f)‖ ^ 2 := by
          have hι_pos : 0 < ‖h1ToL2 U (adj f)‖ ^ 2 := by
            by_contra hle
            push Not at hle
            have : (‖adj f‖ ^ 2) ^ 2 ≤ 0 := hsq.trans (by nlinarith [sq_nonneg ‖f‖])
            nlinarith
          exact hsq.trans_lt (mul_lt_mul_of_pos_right hf_lt hι_pos)
        nlinarith
      have hns := h1_norm_sq_eq U (adj f)
      change (∑ i : Fin d, ‖((adj f).1 : H1Ambient U) i.succ‖ ^ 2) < t * ‖h1ToL2 U (adj f)‖ ^ 2
      linarith
    rw [← hrank]
    exact le_iSup_of_le W' (le_iSup_of_le hfin' (le_iSup_of_le hW' le_rfl))

/-! ## 5. Monotonicity and additivity of `resolventCount` and `opSpecTrace` -/

theorem resolventCount_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : H →L[ℂ] H} (hST : OpLe S T) (μ : ℝ) :
    resolventCount S μ ≤ resolventCount T μ := by
  refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
  exact le_iSup_of_le W (le_iSup_of_le hfin (le_iSup_of_le (fun f hf => (hW f hf).trans_le (hST f)) le_rfl))

theorem resolventCount_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Antitone (resolventCount T) := by
  intro a b hab
  refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
  refine le_iSup_of_le W (le_iSup_of_le hfin (le_iSup_of_le (fun f hf => ?_) le_rfl))
  calc a * ‖(f : H)‖ ^ 2 ≤ b * ‖(f : H)‖ ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ < RCLike.re ⟪(f : H), T (f : H)⟫_ℂ := hW f hf

theorem opSpecTrace_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : H →L[ℂ] H} (hST : OpLe S T) (f : ℝ → ℝ) :
    opSpecTrace S f ≤ opSpecTrace T f := by
  unfold opSpecTrace
  refine lintegral_mono fun μ => mul_le_mul_of_nonneg_left (resolventCount_mono hST μ) zero_le

theorem opSpecTrace_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f μ ∧ 0 ≤ deriv f μ)
    (hg : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g μ ∧ 0 ≤ deriv g μ) :
    opSpecTrace T (fun μ => f μ + g μ) = opSpecTrace T f + opSpecTrace T g := by
  unfold opSpecTrace
  have h1 : ∀ᵐ μ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (deriv (fun x => f x + g x) μ) * resolventCount T μ =
      ENNReal.ofReal (deriv f μ) * resolventCount T μ +
      ENNReal.ofReal (deriv g μ) * resolventCount T μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
    rw [deriv_fun_add (hf μ hμ).1 (hg μ hμ).1,
      ENNReal.ofReal_add (hf μ hμ).2 (hg μ hμ).2, add_mul]
  rw [lintegral_congr_ae h1, lintegral_add_left]
  exact ((measurable_deriv f).ennreal_ofReal.mul (resolventCount_antitone T).measurable)

theorem opSpecTrace_const_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    opSpecTrace T (fun μ => c * f μ) = ENNReal.ofReal c * opSpecTrace T f := by
  unfold opSpecTrace
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ _
  rw [deriv_const_mul_field, ENNReal.ofReal_mul hc, mul_assoc]

/-- Trace monotonicity from Lemma 3.1: if `OpLe T (neumannResolvent V)` and `q` is a smooth
nonincreasing compactly supported test function, then `Tr f(T) ≤ Tr q(H_V)` where
`f(μ) = q(μ⁻¹ - 1)` on `(0, 1]`. -/
theorem opSpecTrace_le_neumannSpecTrace {d : ℕ} (V : Set (Euc d))
    {T : L2Space V →L[ℂ] L2Space V} (hT : OpLe T (neumannResolvent V))
    {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    opSpecTrace T (fun μ => if 0 < μ then q (μ⁻¹ - 1) else 0) ≤ neumannSpecTrace V q := by
  refine (opSpecTrace_mono hT _).trans ?_
  unfold opSpecTrace neumannSpecTrace
  set f : ℝ → ℝ := fun μ => if 0 < μ then q (μ⁻¹ - 1) else 0
  have hderiv_f : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      deriv f μ = -(deriv q (μ⁻¹ - 1)) * (μ ^ 2)⁻¹ := by
    intro μ hμ
    have heq : f =ᶠ[𝓝 μ] (fun x => q (x⁻¹ - 1)) := by
      filter_upwards [Ioi_mem_nhds hμ.1] with x hx
      simp [f, show 0 < x from hx]
    rw [heq.deriv_eq]
    have hq_diff : HasDerivAt q (deriv q (μ⁻¹ - 1)) (μ⁻¹ - 1) :=
      (hq.1.differentiable (by simp) _).hasDerivAt
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(μ ^ 2)⁻¹) μ := by
      simpa using (hasDerivAt_inv hμ.1.ne').sub_const 1
    have hc := hq_diff.comp μ hinv
    change deriv (q ∘ fun x => x⁻¹ - 1) μ = _
    rw [hc.deriv]
    ring
  have hcount_eq : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      resolventCount (neumannResolvent V) μ = neumannCount V (μ⁻¹ - 1) := by
    intro μ hμ
    have ht : 0 < μ⁻¹ - 1 := by
      have : 1 < μ⁻¹ := one_lt_inv₀ hμ.1 |>.mpr hμ.2
      linarith
    rw [neumannCount_eq_resolventCount V ht]
    congr 1
    field_simp [hμ.1.ne']
    ring
  have hrew : ∫⁻ μ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv f μ) * resolventCount (neumannResolvent V) μ =
      ∫⁻ μ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (-deriv q (μ⁻¹ - 1)) * neumannCount V (μ⁻¹ - 1) * ENNReal.ofReal ((μ ^ 2)⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
    rw [hderiv_f μ hμ, hcount_eq μ hμ]
    have hneg_nn : 0 ≤ -deriv q (μ⁻¹ - 1) := by
      have ht : 0 < μ⁻¹ - 1 := by
        have : 1 < μ⁻¹ := (one_lt_inv₀ hμ.1).mpr hμ.2
        linarith
      have hhd : HasDerivAt q (deriv q (μ⁻¹ - 1)) (μ⁻¹ - 1) :=
        (hq.1.differentiable (by simp) _).hasDerivAt
      have hle : deriv q (μ⁻¹ - 1) ≤ 0 := by
        have hsl := hhd.tendsto_slope_zero_right
        refine le_of_tendsto hsl ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hpos : 0 < r := hr
        rw [smul_eq_mul]
        have hqle : q (μ⁻¹ - 1 + r) ≤ q (μ⁻¹ - 1) := hq.2.1 _ _ ht.le (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by linarith)
      linarith
    rw [ENNReal.ofReal_mul hneg_nn]
    ring
  rw [hrew]
  have hchg : ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      ∫⁻ μ in Set.Ioo (0 : ℝ) 1, F (μ⁻¹ - 1) * ENNReal.ofReal ((μ ^ 2)⁻¹) =
        ∫⁻ t in Set.Ioi (0 : ℝ), F t := by
    intro F _
    have hinj : InjOn (fun μ : ℝ => μ⁻¹ - 1) (Set.Ioo 0 1) := by
      intro a _ b _ hab
      have : a⁻¹ = b⁻¹ := by linarith
      exact inv_injective this
    have himg : (fun μ : ℝ => μ⁻¹ - 1) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
      ext t
      simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨μ, ⟨h0, h1⟩, rfl⟩
        have : 1 < μ⁻¹ := (one_lt_inv₀ h0).mpr h1
        linarith
      · intro ht
        refine ⟨(1 + t)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
        simp
    have hderiv : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ => x⁻¹ - 1) (-(μ ^ 2)⁻¹) (Set.Ioo 0 1) μ := fun μ hμ =>
      ((hasDerivAt_inv hμ.1.ne').sub_const 1).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hμ.1 2)), mul_comm]
  have hmeas_count : Measurable (neumannCount V) := by
    have hmono : Monotone (neumannCount V) := by
      intro s t hst
      refine iSup_le fun W => iSup_le fun hfin => iSup_le fun hW => ?_
      refine le_iSup_of_le W (le_iSup_of_le hfin (le_iSup_of_le (fun v hv => ?_) le_rfl))
      calc ∑ i : Fin d, ‖((v : H1Space V).1 : H1Ambient V) i.succ‖ ^ 2
          < s * ‖((v : H1Space V).1 : H1Ambient V) 0‖ ^ 2 := hW v hv
        _ ≤ t * ‖((v : H1Space V).1 : H1Ambient V) 0‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hst (sq_nonneg _)
    exact hmono.measurable
  rw [hchg (fun t => ENNReal.ofReal (-deriv q t) * neumannCount V t)
    (((measurable_deriv q).neg.ennreal_ofReal).mul hmeas_count)]

end NeumannPerim
