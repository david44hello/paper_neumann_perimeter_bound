-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Support

/-!
# Core Definitions and Cited Inputs for the Sharp Neumann Perimeter Bound

All definitions appearing in the compared statements live in this single file:
1. Euclidean geometry, dilation, shifts, half-spaces, volume, and De Giorgi perimeter.
2. Semiclassical Weyl constants `L_{σ, n}`, free heat kernel `G_t`, heat loss `H_r(U)`,
   and Nie's threshold `σ_d`.
3. Concrete `L²(U)`, concrete weak Sobolev space `H¹(U)`, concrete Neumann resolvent
   `(1 + H_U)⁻¹ = ι_U ∘ ι_U^*`, free resolvent `R = (1 - Δ)⁻¹`, and the Lemma 3.1
   comparison operators `A, J, B, C, S, T` on `L²(V)`.
4. Variational spectral counting function `N(U, t)`, Neumann Riesz means `R_σ(U, E)`,
   and spectral averages `Tr q(H_U)` (valid for discrete or non-discrete spectrum).
5. Typed external/cited input interfaces (never axioms):
   - `DeGiorgiBlowUpData` (`[BV, p. 21]`, `[Galerne, 2011]`)
   - `ResolventSpectralBackground` (standard trace-class / Plancherel / Jensen background)
   - `NieCountingBound` (`[Nie, Theorem 1.3 (6)]`)
   - `NieInfinitePerimeterBound` (`[Nie, Corollary 1.2 (4)]`)
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace NeumannPerim

/-! ## 1. Euclidean space, dilation, translation, half-space, volume, and De Giorgi perimeter -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Lebesgue volume `|U| ∈ ℝ` of a set `U ⊂ ℝ^d`. -/
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue volume `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. In particular `h⁻¹ Ω = dilateSet h⁻¹ Ω`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}

/-- Shifted set `V - x = {y : x + y ∈ V}`. -/
def shiftSet {d : ℕ} (V : Set (Euc d)) (x : Euc d) : Set (Euc d) :=
  {y : Euc d | x + y ∈ V}

/-- Model half-space `H_s = {y ∈ ℝ^d : y_d > -s}` for `d ≥ 1` and `s ∈ ℝ`. -/
def halfSpace {d : ℕ} (hd : 0 < d) (s : ℝ) : Set (Euc d) :=
  {y : Euc d | -s < y ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩}

/-- Divergence `div φ(x) = ∑_i ∂_i φ_i(x)` of a vector field `φ : ℝ^d → ℝ^d`. -/
def divField {d : ℕ} (φ : Euc d → Euc d) (x : Euc d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- De Giorgi distributional perimeter `Per(Ω) = |D 1_Ω|(ℝ^d) ∈ [0, ∞]`. -/
def perimeter {d : ℕ} (Ω : Set (Euc d)) : ℝ≥0∞ :=
  ⨆ (φ : Euc d → Euc d)
    (_ : ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, divField φ x)

/-- Finite De Giorgi perimeter `Per(Ω) < ∞`. -/
def HasFinitePerimeter {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  perimeter Ω < ⊤

/-- Real value of the De Giorgi perimeter `Per(Ω).toReal`. -/
def perReal {d : ℕ} (Ω : Set (Euc d)) : ℝ :=
  (perimeter Ω).toReal

/-! ## 2. Semiclassical Weyl constants, heat kernel, and free heat loss -/

/-- Semiclassical constant `L_{σ,n} = (2π)^{-n} ∫_{|p| < 1} (1 - |p|²)^σ dp` for `σ ≥ 0`, `n ≥ 1`. -/
def semiclassicalConst (σ : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ)) *
    ∫ p in {p : Euc n | ‖p‖ < 1}, (1 - ‖p‖ ^ 2) ^ σ

/-- Free Euclidean heat kernel `G_t(z) = (4π t)^{-d/2} exp(-|z|² / (4t))`. -/
def heatKernel (d : ℕ) (t : ℝ) (z : Euc d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))

/-- Free heat loss `H_r(U) = |U| - ⟨1_U, e^{r² Δ} 1_U⟩ = (1/2) ∫ G_{r²}(z) |U △ (U + z)| dz`. -/
def heatLoss {d : ℕ} (U : Set (Euc d)) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ z : Euc d, heatKernel d (r ^ 2) z *
      (volume (symmDiff U ((fun x => x + z) ⁻¹' U))).toReal

/-- Nie's critical Riesz exponent `σ_d = 1/2 - 10⁻¹⁰ / (d log(2d))`. -/
def nieThreshold (d : ℕ) : ℝ :=
  1 / 2 - (10 : ℝ) ^ (-10 : ℤ) / ((d : ℝ) * Real.log (2 * (d : ℝ)))

/-- Free resolvent kernel `r(z) = ∫_0^∞ e^{-t} G_t(z) dt` of `(1 - Δ)⁻¹` on `ℝ^d`. -/
def freeResolventKernel (d : ℕ) (z : Euc d) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * heatKernel d t z

/-- Convolution power kernel `r_j(z) = ∫_0^∞ e^{-t} t^{j-1}/(j-1)! G_t(z) dt` (`j ≥ 1`). -/
def freeResolventKernelPow (d : ℕ) (j : ℕ) (z : Euc d) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    Real.exp (-t) * t ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) * heatKernel d t z

/-- Tangential frequency weight `κ(p) = √(1 + |p|²)` on `ℝ^{d-1}`. -/
def fibreKappa {n : ℕ} (p : Euc n) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2)

/-- One-dimensional free resolvent kernel `r_p(s) = e^{-κ |s|} / (2 κ)` in fibre `p`. -/
def fibreKernel {n : ℕ} (p : Euc n) (s : ℝ) : ℝ :=
  Real.exp (-(fibreKappa p) * |s|) / (2 * fibreKappa p)

/-- Iterated 1D convolution power `r_p^{*m}(s)` of the fibre kernel `r_p`. -/
def fibreKernelPow {n : ℕ} (p : Euc n) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fibreKernel p
  | m + 2 => fun s => ∫ t : ℝ, fibreKernelPow p (m + 1) (s - t) * fibreKernel p t

/-! ## 3. Concrete `L²(U)`, Sobolev space `H¹(U)`, and Neumann resolvent `(1 + H_U)⁻¹` -/

/-- Complex `L²(U)` with respect to restricted Lebesgue measure. -/
abbrev L2Space {d : ℕ} (U : Set (Euc d)) : Type :=
  Lp ℂ 2 (volume.restrict U)

/-- Complex `L²(ℝ^d)` identified with `L2Space Set.univ`. -/
abbrev L2Full (d : ℕ) : Type :=
  L2Space (Set.univ : Set (Euc d))

/-- Vector space `L²(U; ℂ^{d+1}) = L²(U) × L²(U)^d` holding `(u, ∇u)`. -/
abbrev H1Ambient {d : ℕ} (U : Set (Euc d)) : Type :=
  PiLp 2 (fun _ : Fin (d + 1) => L2Space U)

/-- Full-space vector Hilbert space `L²(ℝ^d; ℂ^{d+1})`. -/
abbrev VecL2 (d : ℕ) : Type :=
  H1Ambient (Set.univ : Set (Euc d))

/-- Partial derivative `∂_i φ(x)` of a complex test function `φ : ℝ^d → ℂ`. -/
def partialDerivC {d : ℕ} (i : Fin d) (φ : Euc d → ℂ) (x : Euc d) : ℂ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Compactly supported smooth complex test functions inside `U`. -/
def IsSmoothCompactTest {d : ℕ} (U : Set (Euc d)) (φ : Euc d → ℂ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- A continuous compactly supported function belongs to `L²(U)`. -/
theorem memLp_of_continuous_hasCompactSupport {d : ℕ} {U : Set (Euc d)} {ψ : Euc d → ℂ}
    (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    MemLp ψ 2 (volume.restrict U) :=
  (hcont.memLp_of_hasCompactSupport hsupp).restrict U

/-- The conjugated `i`-th partial derivative of a smooth compactly supported test function
belongs to `L²(U)`. -/
theorem memLp_star_partialDerivC {d : ℕ} {U : Set (Euc d)} {i : Fin d} {φ : Euc d → ℂ}
    (hφ : IsSmoothCompactTest U φ) :
    MemLp (fun x => star (partialDerivC i φ x)) 2 (volume.restrict U) := by
  refine memLp_of_continuous_hasCompactSupport ?_ ?_
  · exact continuous_star.comp
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  · exact HasCompactSupport.comp_left (g := fun L : Euc d →L[ℝ] ℂ => star (L (EuclideanSpace.single i 1)))
      (hφ.2.1.fderiv ℝ) (by simp)

/-- The conjugate of a smooth compactly supported test function belongs to `L²(U)`. -/
theorem memLp_star_test {d : ℕ} {U : Set (Euc d)} {φ : Euc d → ℂ}
    (hφ : IsSmoothCompactTest U φ) :
    MemLp (fun x => star (φ x)) 2 (volume.restrict U) :=
  memLp_of_continuous_hasCompactSupport
    (continuous_star.comp hφ.1.continuous)
    (HasCompactSupport.comp_left (g := star) hφ.2.1 (star_zero ℂ))

/-- Continuous linear functional `v ↦ ∫_U v_0 ∂_i φ + ∫_U v_{i+1} φ` testing the weak gradient
condition against a smooth compactly supported function `φ` in `U`. -/
def weakGradFunctional {d : ℕ} (U : Set (Euc d)) (i : Fin d) (φ : Euc d → ℂ)
    (hφ : IsSmoothCompactTest U φ) : H1Ambient U →L[ℂ] ℂ :=
  (innerSL ℂ ((memLp_star_partialDerivC (i := i) hφ).toLp _)).comp
    (PiLp.proj 2 (fun _ : Fin (d + 1) => L2Space U) 0) +
  (innerSL ℂ ((memLp_star_test hφ).toLp _)).comp
    (PiLp.proj 2 (fun _ : Fin (d + 1) => L2Space U) i.succ)

/-- Concrete weak Sobolev space `H¹(U)` as a closed subspace of `L²(U) × L²(U)^d`. -/
def H1Submodule {d : ℕ} (U : Set (Euc d)) : Submodule ℂ (H1Ambient U) :=
  ⨅ (i : Fin d) (φ : Euc d → ℂ) (hφ : IsSmoothCompactTest U φ),
    LinearMap.ker (weakGradFunctional U i φ hφ).toLinearMap

theorem isClosed_H1Submodule {d : ℕ} (U : Set (Euc d)) :
    IsClosed (H1Submodule U : Set (H1Ambient U)) := by
  unfold H1Submodule
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    (weakGradFunctional U i φ hφ).isClosed_ker

instance instCompleteSpaceH1Submodule {d : ℕ} (U : Set (Euc d)) :
    CompleteSpace (H1Submodule U) :=
  (isClosed_H1Submodule U).completeSpace_coe

/-- Concrete Hilbert space `H¹(U)` with inner product `⟨u, v⟩_{L²(U)} + ⟨∇u, ∇v⟩_{L²(U)}`. -/
abbrev H1Space {d : ℕ} (U : Set (Euc d)) : Type :=
  ↥(H1Submodule U)

/-- Continuous inclusion `ι_U : H¹(U) →L[ℂ] L²(U)` taking the scalar component `u`. -/
def h1ToL2 {d : ℕ} (U : Set (Euc d)) : H1Space U →L[ℂ] L2Space U :=
  (PiLp.proj 2 (fun _ : Fin (d + 1) => L2Space U) 0).comp (H1Submodule U).subtypeL

/-- Concrete Neumann resolvent `(1 + H_U)⁻¹ = ι_U ∘ ι_U^* : L²(U) →L[ℂ] L²(U)`. -/
def neumannResolvent {d : ℕ} (U : Set (Euc d)) : L2Space U →L[ℂ] L2Space U :=
  (h1ToL2 U).comp (ContinuousLinearMap.adjoint (h1ToL2 U))

/-- Concrete free resolvent `R = (1 - Δ)⁻¹` on `L²(ℝ^d)`. -/
def freeResolvent (d : ℕ) : L2Full d →L[ℂ] L2Full d :=
  neumannResolvent (Set.univ : Set (Euc d))

/-- The isometry `D : H¹(ℝ^d) →L[ℂ] VecL2 d` sending `u` to `(u, ∇u)`. -/
def D_op (d : ℕ) : H1Space (Set.univ : Set (Euc d)) →L[ℂ] VecL2 d :=
  (H1Submodule (Set.univ : Set (Euc d))).subtypeL

/-- Orthogonal projection `Π = D D^*` onto `D H¹(ℝ^d)` in `VecL2 d`. -/
def Pi_op (d : ℕ) : VecL2 d →L[ℂ] VecL2 d :=
  (D_op d).comp (ContinuousLinearMap.adjoint (D_op d))

/-! ## 4. Concrete zero-extension and Lemma 3.1 comparison operators -/

theorem memLp_extendZero {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (f : L2Space V) :
    MemLp (V.indicator (f : Euc d → ℂ)) 2 (volume.restrict (Set.univ : Set (Euc d))) := by
  rw [Measure.restrict_univ, memLp_indicator_iff_restrict hV.nullMeasurableSet]
  exact Lp.memLp f

theorem extendZero_add {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (f g : L2Space V) :
    (memLp_extendZero hV (f + g)).toLp _ =
      (memLp_extendZero hV f).toLp _ + (memLp_extendZero hV g).toLp _ := by
  rw [← MemLp.toLp_add]
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  rw [Measure.restrict_univ]
  have hae : ∀ᵐ x ∂(volume.restrict V), (f + g : L2Space V) x = f x + g x := Lp.coeFn_add f g
  rw [ae_restrict_iff' hV] at hae
  filter_upwards [hae] with x hx
  by_cases hxV : x ∈ V
  · simp only [Pi.add_apply, Set.indicator_of_mem hxV]
    exact hx hxV
  · simp [Set.indicator_of_notMem hxV]

theorem extendZero_smul {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (c : ℂ) (f : L2Space V) :
    (memLp_extendZero hV (c • f)).toLp _ = c • (memLp_extendZero hV f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
  rw [Measure.restrict_univ]
  have hae : ∀ᵐ x ∂(volume.restrict V), (c • f : L2Space V) x = c • f x := Lp.coeFn_smul c f
  rw [ae_restrict_iff' hV] at hae
  filter_upwards [hae] with x hx
  by_cases hxV : x ∈ V
  · simp only [Pi.smul_apply, Set.indicator_of_mem hxV]
    exact hx hxV
  · simp [Set.indicator_of_notMem hxV]

theorem extendZero_norm {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (f : L2Space V) :
    ‖(memLp_extendZero hV f).toLp _‖ = ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, Measure.restrict_univ,
    eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet]

/-- Isometric zero-extension `L²(V) →ₗᵢ[ℂ] L²(ℝ^d)`. -/
def extendZero {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    L2Space V →ₗᵢ[ℂ] L2Full d where
  toFun f := (memLp_extendZero hV f).toLp _
  map_add' := extendZero_add hV
  map_smul' := extendZero_smul hV
  norm_map' := extendZero_norm hV

/-- Adjoint restriction `L²(ℝ^d) →L[ℂ] L²(V)` (left inverse of `extendZero`). -/
def restrictL2 {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    L2Full d →L[ℂ] L2Space V :=
  ContinuousLinearMap.adjoint (extendZero hV).toContinuousLinearMap

theorem extendZeroVec_norm {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (v : H1Ambient V) :
    ‖(WithLp.toLp 2 (fun k => extendZero hV (v k)) : VecL2 d)‖ = ‖v‖ := by
  simp only [PiLp.norm_eq_of_L2, (extendZero hV).norm_map]

/-- Componentwise isometric zero-extension `L²(V; ℂ^{d+1}) →ₗᵢ[ℂ] L²(ℝ^d; ℂ^{d+1})`. -/
def extendZeroVec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    H1Ambient V →ₗᵢ[ℂ] VecL2 d where
  toFun v := WithLp.toLp 2 (fun k => extendZero hV (v k))
  map_add' v w := PiLp.ext fun k => map_add (extendZero hV) (v k) (w k)
  map_smul' c v := PiLp.ext fun k => map_smul (extendZero hV) c (v k)
  norm_map' := extendZeroVec_norm hV

/-- Componentwise restriction `L²(ℝ^d; ℂ^{d+1}) →L[ℂ] L²(V; ℂ^{d+1})`. -/
def restrictVec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) :
    VecL2 d →L[ℂ] H1Ambient V :=
  ContinuousLinearMap.adjoint (extendZeroVec hV).toContinuousLinearMap

/-- Orthogonal projection `X_V` onto `L²(V; ℂ^{d+1})` inside `VecL2 d`. -/
def X_vec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) : VecL2 d →L[ℂ] VecL2 d :=
  (extendZeroVec hV).toContinuousLinearMap.comp (restrictVec hV)

/-- Complementary exterior projection `Y_V = I - X_V` on `VecL2 d`. -/
def Y_vec {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) : VecL2 d →L[ℂ] VecL2 d :=
  ContinuousLinearMap.id ℂ (VecL2 d) - X_vec hV

/-- Compressed free resolvent `A_V = X R X` acting on `L²(V)`. -/
def A_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) : L2Space V →L[ℂ] L2Space V :=
  (restrictL2 hV).comp ((freeResolvent d).comp (extendZero hV).toContinuousLinearMap)

/-- Exterior resolvent gradient operator `J_V = Y D R X : L²(V) →L[ℂ] VecL2 d`. -/
def J_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) : L2Space V →L[ℂ] VecL2 d :=
  (Y_vec hV).comp ((D_op d).comp ((ContinuousLinearMap.adjoint (h1ToL2 Set.univ)).comp
    (extendZero hV).toContinuousLinearMap))

/-- Smoothed exterior operator `B_V = F J_V` for a self-adjoint contraction `F`. -/
def B_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (F : VecL2 d →L[ℂ] VecL2 d) :
    L2Space V →L[ℂ] VecL2 d :=
  F.comp (J_on hV)

/-- Central positive operator `C_V = I - F Y (I - Π) Y F` on `VecL2 d`. -/
def C_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (F : VecL2 d →L[ℂ] VecL2 d) :
    VecL2 d →L[ℂ] VecL2 d :=
  ContinuousLinearMap.id ℂ (VecL2 d) -
    F.comp ((Y_vec hV).comp ((ContinuousLinearMap.id ℂ (VecL2 d) - Pi_op d).comp
      ((Y_vec hV).comp F)))

/-- Positive boundary correction `S_V = 4 B_V^* C_V B_V` on `L²(V)`. -/
def S_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (F : VecL2 d →L[ℂ] VecL2 d) :
    L2Space V →L[ℂ] L2Space V :=
  (4 : ℂ) • ((ContinuousLinearMap.adjoint (B_on hV F)).comp ((C_on hV F).comp (B_on hV F)))

/-- Comparison operator `T_V = A_V + S_V` on `L²(V)`. -/
def T_on {d : ℕ} {V : Set (Euc d)} (hV : MeasurableSet V) (F : VecL2 d →L[ℂ] VecL2 d) :
    L2Space V →L[ℂ] L2Space V :=
  A_on hV + S_on hV F

/-- A bounded self-adjoint contraction `F` on `VecL2 d` (e.g. `F = e^{ε Δ}`). -/
def IsSelfAdjointContraction {d : ℕ} (F : VecL2 d →L[ℂ] VecL2 d) : Prop :=
  ContinuousLinearMap.adjoint F = F ∧ ‖F‖ ≤ 1

/-! ## 5. Spectral counting function, Riesz means, spectral traces, and operator order -/

/-- Variational spectral count `rank 1_{(μ, ∞)}(K) ∈ [0, ∞]` of a bounded self-adjoint operator `K`. -/
def resolventCount {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (μ : ℝ) : ℝ≥0∞ :=
  ⨆ (W : Submodule ℂ H) (_ : FiniteDimensional ℂ W)
    (_ : ∀ f : W, f ≠ 0 → μ * ‖(f : H)‖ ^ 2 < RCLike.re ⟪(f : H), K (f : H)⟫_ℂ),
    (Module.finrank ℂ W : ℝ≥0∞)

/-- Variational Neumann spectral counting function `N(U, t) = rank 1_{[0, t)}(H_U) ∈ [0, ∞]`. -/
def neumannCount {d : ℕ} (U : Set (Euc d)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (W : Submodule ℂ (H1Space U)) (_ : FiniteDimensional ℂ W)
    (_ : ∀ v : W, v ≠ 0 →
      (∑ i : Fin d, ‖((v : H1Space U).1 : H1Ambient U) i.succ‖ ^ 2) <
        t * ‖((v : H1Space U).1 : H1Ambient U) 0‖ ^ 2),
    (Module.finrank ℂ W : ℝ≥0∞)

/-- Neumann Riesz mean `R_σ(U, E) = Tr(E - H_U)_+^σ ∈ [0, ∞]` via its exact layer-cake integral
`∫_0^E σ (E - t)^{σ-1} N(U, t) dt` (valid for discrete or non-discrete spectrum). -/
def neumannRieszMean {d : ℕ} (U : Set (Euc d)) (σ E : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (0 : ℝ) E,
    ENNReal.ofReal (σ * (E - t) ^ (σ - 1)) * neumannCount U t

/-- Spectral trace `Tr q(H_U) ∈ [0, ∞]` for a nonincreasing smooth compactly supported
test function `q : [0, ∞) → ℝ`, via `∫_0^∞ (-q'(t)) N(U, t) dt`. -/
def neumannSpecTrace {d : ℕ} (U : Set (Euc d)) (q : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (-deriv q t) * neumannCount U t

/-- Operator spectral trace `Tr f(T) ∈ [0, ∞]` for `0 ≤ T ≤ I` and nondecreasing `f` on `[0, 1]`
with `f(0) = 0`, via `∫_0^1 f'(μ) rank 1_{(μ, ∞)}(T) dμ`. -/
def opSpecTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ μ in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (deriv f μ) * resolventCount T μ

/-- Operator order `S ≤ T` on a complex Hilbert space (`∀ f, Re ⟨f, S f⟩ ≤ Re ⟨f, T f⟩`). -/
def OpLe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S T : H →L[ℂ] H) : Prop :=
  ∀ f : H, RCLike.re ⟪f, S f⟫_ℂ ≤ RCLike.re ⟪f, T f⟫_ℂ

/-- Smooth nonincreasing compactly supported test function `q : [0, ∞) → ℝ` (Proposition 5.1). -/
def IsSmoothTestQ (q : ℝ → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) q ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → q t ≤ q s) ∧
  (∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, M ≤ s → q s = 0)

/-- Extended-real normalized excess `E^{-σ-(d-1)/2} (R_σ(Ω, E) - L_{σ,d} |Ω| E^{σ+d/2}) ∈ EReal`. -/
def normalizedRieszExcess {d : ℕ} (Ω : Set (Euc d)) (σ E : ℝ) : EReal :=
  if neumannRieszMean Ω σ E = ⊤ then (⊤ : EReal)
  else
    (((E ^ (-σ - ((d : ℝ) - 1) / 2)) *
      ((neumannRieszMean Ω σ E).toReal -
        semiclassicalConst σ d * vol Ω * E ^ (σ + (d : ℝ) / 2))) : ℝ)

/-- Extended-real normalized test-function excess
`h^{d-1} (Tr q(H_{h⁻¹ Ω}) - |h⁻¹ Ω| ∫ q(|p|²) dp / (2π)^d) ∈ EReal`. -/
def normalizedTestExcess {d : ℕ} (Ω : Set (Euc d)) (q : ℝ → ℝ) (h : ℝ) : EReal :=
  if neumannSpecTrace (dilateSet h⁻¹ Ω) q = ⊤ then (⊤ : EReal)
  else
    (((h ^ ((d : ℝ) - 1)) *
      ((neumannSpecTrace (dilateSet h⁻¹ Ω) q).toReal -
        vol (dilateSet h⁻¹ Ω) *
          ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, q (‖p‖ ^ 2)))) : ℝ)

/-! ## 6. Lemma 2.1 predicates and typed external/cited input structures (zero axioms) -/

/-- Orthogonal/rotation invariance of a set observable `a(V)`. -/
def IsRotationInvariant {d : ℕ} (a : Set (Euc d) → ℝ) : Prop :=
  ∀ (U : Euc d ≃ₗᵢ[ℝ] Euc d) (V : Set (Euc d)), MeasurableSet V → a (U ⁻¹' V) = a V

/-- Local `L¹` convergence of indicators `1_{V(h)} → 1_{V₀}` as `h → 0⁺`. -/
def TendstoLocalL1 {d : ℕ} (V : ℝ → Set (Euc d)) (V₀ : Set (Euc d)) : Prop :=
  ∀ R : ℝ, 0 < R →
    Tendsto (fun h : ℝ => volume ((symmDiff (V h) V₀) ∩ Metric.ball (0 : Euc d) R))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Continuity of `a(V)` under local `L¹` convergence of indicators. -/
def IsLocallyL1Continuous {d : ℕ} (a : Set (Euc d) → ℝ) : Prop :=
  ∀ (V : ℝ → Set (Euc d)) (V₀ : Set (Euc d)),
    (∀ h : ℝ, 0 < h → MeasurableSet (V h)) →
    MeasurableSet V₀ →
    TendstoLocalL1 V V₀ →
    Tendsto (fun h : ℝ => a (V h)) (𝓝[>] (0 : ℝ)) (𝓝 (a V₀))

/-- Domination of `a(V)` by `b(V) = ∫_{Vᶜ} k(z) dz` with `k > 0` a.e. and finite first moment. -/
def LocalMajorant {d : ℕ} (k : Euc d → ℝ) (a : Set (Euc d) → ℝ) : Prop :=
  Measurable k ∧
  (∀ᵐ z : Euc d, 0 < k z) ∧
  Integrable (fun z : Euc d => (1 + ‖z‖) * k z) ∧
  (∀ V : Set (Euc d), MeasurableSet V → |a V| ≤ ∫ z in Vᶜ, k z)

/-- **Cited/Textbook BV input** for a measurable finite-volume finite-perimeter set `Ω ⊂ ℝ^d`:
De Giorgi's reduced-boundary structure & blow-up theorem (Górny, *Functions of Bounded Variation
and Their Applications*, 2025, p. 21) and the distributional segment domination + Galerne
covariogram derivative formula (Galerne, *Image Anal. Stereol.* **30** (2011), 39–51).
Used exclusively as a typed hypothesis for Lemma 2.1 (`local`). -/
structure DeGiorgiBlowUpData {d : ℕ} (Ω : Set (Euc d)) where
  /-- Perimeter measure `μ = |D 1_Ω|` on `ℝ^d`. -/
  μ : Measure (Euc d)
  μ_finite : IsFiniteMeasure μ
  μ_total : (μ Set.univ).toReal = perReal Ω
  /-- Unit outer normal `n(y)` (`‖n(y)‖ = 1` `μ`-a.e.). -/
  outerNormal : Euc d → Euc d
  outerNormal_measurable : Measurable outerNormal
  outerNormal_unit : ∀ᵐ y ∂μ, ‖outerNormal y‖ = 1
  /-- De Giorgi blow-up: `(Ω - y)/h → {w : ⟨n(y), w⟩ < 0}` in local `L¹` for `μ`-a.e. `y`. -/
  blowUp : ∀ᵐ y ∂μ,
    TendstoLocalL1 (fun h => dilateSet h⁻¹ (shiftSet Ω y))
      {w : Euc d | inner ℝ (outerNormal y) w < 0}
  /-- Distributional segment domination + Galerne covariogram mass limit:
  for every `z` and bounded measurable `g` (`|g| ≤ 1`), the positive-part integral
  `h⁻¹ ∫ g((Ω-x)/h) (1_Ω(x) - 1_Ω(x+hz))_+ dx` differs from
  `∫_0^1 ∫ g((Ω - (y - thz))/h) (z · n(y))_+ dμ(y) dt` by `o(1)` as `h → 0⁺`,
  and is uniformly bounded in modulus by `‖z‖ * perReal Ω`. -/
  segment_approx : ∀ (z : Euc d) (g : Set (Euc d) → ℝ),
    (∀ V, |g V| ≤ 1) →
    (∀ h : ℝ, 0 < h → Measurable (fun x : Euc d => g (dilateSet h⁻¹ (shiftSet Ω x)))) →
    (∀ h : ℝ, 0 < h →
      |(h⁻¹ * ∫ x in Ω \ ((fun y => y + h • z) ⁻¹' Ω), g (dilateSet h⁻¹ (shiftSet Ω x)))| ≤
        ‖z‖ * perReal Ω) ∧
    Tendsto (fun h : ℝ =>
      (h⁻¹ * ∫ x in Ω \ ((fun y => y + h • z) ⁻¹' Ω), g (dilateSet h⁻¹ (shiftSet Ω x))) -
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ∫ y : Euc d,
          g (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
            max (inner ℝ z (outerNormal y)) 0 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- **Cited Input — Nie (2026), Theorem 1.3 (6)** (`neumann-riesz-means-below-half`, v1.0, p. 2):
Pointwise one-sided lower bound for the Neumann spectral counting function `N(V, t)` on any
finite-volume open set `V ⊂ ℝ^d` (`d ≥ 2`), with remainder `3500 d H_{1/√t}(V)`. -/
def NieCountingBound (d : ℕ) : Prop :=
  ∀ (V : Set (Euc d)), IsFiniteVolOpen V → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal
      (semiclassicalConst 0 d * t ^ ((d : ℝ) / 2) *
        (vol V - 3500 * (d : ℝ) * heatLoss V (t ^ (-(1 / 2 : ℝ))))) ≤
      neumannCount V t

/-- **Cited Input — Nie (2026), Corollary 1.2 (4)** (`neumann-riesz-means-below-half`, v1.0, p. 2):
When `Per(Ω) = ∞` and `σ ≥ σ_d = 1/2 - 10⁻¹⁰/(d log(2d))`, the normalized Riesz-mean excess
has lower limit `+∞` as `E → ∞`. -/
def NieInfinitePerimeterBound (d : ℕ) : Prop :=
  ∀ (Ω : Set (Euc d)), IsFiniteVolOpen Ω → perimeter Ω = ⊤ →
    ∀ σ : ℝ, nieThreshold d ≤ σ →
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop = (⊤ : EReal)

/-- Positivity of dimension from `2 ≤ d`. -/
theorem dim_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 0 < d :=
  lt_of_lt_of_le Nat.two_pos hd

/-- Measurability of `dilateSet h⁻¹ Ω` for open `Ω`. -/
theorem measurableSet_dilateSet_inv {d : ℕ} (h : ℝ) {Ω : Set (Euc d)} (hΩ : IsOpen Ω) :
    MeasurableSet (dilateSet h⁻¹ Ω) :=
  (hΩ.preimage (continuous_const_smul (h⁻¹)⁻¹)).measurableSet

/-- **Textbook Fourier / Trace-Class / Spectral-Measure Input** for a finite-volume finite-perimeter
open set `Ω ⊂ ℝ^d` (`d ≥ 2`, `hΩ : IsFiniteVolOpen Ω`).
Contains ONLY standard functional-analysis facts (Reed–Simon I/IV, Simon *Trace Ideals*,
Lieb–Loss *Analysis*):
1. Heat smoothing contractions `F_ε = e^{ε Δ}` on `VecL2 d`.
2. Hilbert–Schmidt kernel representation of power traces (`m > d/2`, `m ≥ 2`) expressing
   `|V| (2π)^{-d} ∫ (1+|p|²)^{-m} dp - Tr(A_V^m) = ∫_V a₀(V - x) dx` and
   `Tr(T_V^m - A_V^m) = ∫_V a_corr(ε, V - x) dx` for rotation-invariant, locally-`L¹`-continuous,
   majorized observables `a₀, a_corr` (so Lemma 2.1 applies!).
3. Tangential Plancherel on the half-space `H_s` relating `∫_0^∞ (-a₀(H_s) + a_corr(ε, H_s)) ds`
   to the 1D fibre integral whose `ε → 0⁺` limit equals `∫_{ℝ^{d-1}} (∫_0^∞ r_p^{*m}(2s) ds) dp/(2π)^{d-1}`
   (which `FlatFibre.lean` evaluates in Lean to `(1/4) ∫ (1+|p|²)^{-m} dp/(2π)^{d-1}`!).
4. Compact self-adjoint spectral calculus for `A_V` (scalar Jensen for convex `φ`, trace
   additivity on polynomials of degree `≥ m`). -/
structure ResolventSpectralBackground {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hΩ : IsFiniteVolOpen Ω) where
  /-- Heat smoothing family `F_ε = e^{ε Δ}` acting componentwise on `VecL2 d`. -/
  heatOp : ℝ → (VecL2 d →L[ℂ] VecL2 d)
  heatOp_sa_contraction : ∀ ε : ℝ, 0 < ε → IsSelfAdjointContraction (heatOp ε)
  /-- Power trace finiteness for `A_{h⁻¹ Ω}` and `T_{h⁻¹ Ω}` when `m > d/2`, `m ≥ 2`. -/
  power_trace_finite : ∀ (m : ℕ), d < 2 * m → 2 ≤ m → ∀ (ε h : ℝ), 0 < ε → 0 < h →
    opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m) ≠ ⊤ ∧
    opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (heatOp ε)) (fun t => t ^ m) ≠ ⊤
  /-- Compression deficit local observable `a₀(W)` and its majorant `k₀` (Section 4.1). -/
  a0 : ℕ → Set (Euc d) → ℝ
  k0 : ℕ → Euc d → ℝ
  a0_rot : ∀ m, d < 2 * m → 2 ≤ m → IsRotationInvariant (a0 m)
  a0_cont : ∀ m, d < 2 * m → 2 ≤ m → IsLocallyL1Continuous (a0 m)
  a0_maj : ∀ m, d < 2 * m → 2 ≤ m → LocalMajorant (k0 m) (a0 m)
  a0_trace_eq : ∀ (m : ℕ), d < 2 * m → 2 ≤ m → ∀ h : ℝ, 0 < h →
    vol (dilateSet h⁻¹ Ω) *
        ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))) -
      (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal =
      ∫ x in dilateSet h⁻¹ Ω, a0 m (shiftSet (dilateSet h⁻¹ Ω) x)
  /-- Correction trace local observable `a_corr(m, ε, W) = ∑_{l+j=m-1} a_{lj}(W)` and
  its majorant `k_corr` (Section 4.2). -/
  aCorr : ℕ → ℝ → Set (Euc d) → ℝ
  kCorr : ℕ → ℝ → Euc d → ℝ
  aCorr_rot : ∀ m, d < 2 * m → 2 ≤ m → ∀ ε : ℝ, 0 < ε → IsRotationInvariant (aCorr m ε)
  aCorr_cont : ∀ m, d < 2 * m → 2 ≤ m → ∀ ε : ℝ, 0 < ε → IsLocallyL1Continuous (aCorr m ε)
  aCorr_maj : ∀ m, d < 2 * m → 2 ≤ m → ∀ ε : ℝ, 0 < ε → LocalMajorant (kCorr m ε) (aCorr m ε)
  aCorr_trace_eq : ∀ (m : ℕ), d < 2 * m → 2 ≤ m → ∀ ε h : ℝ, 0 < ε → 0 < h →
    (opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (heatOp ε)) (fun t => t ^ m)).toReal -
      (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal =
      ∫ x in dilateSet h⁻¹ Ω, aCorr m ε (shiftSet (dilateSet h⁻¹ Ω) x)
  /-- Tangential Plancherel on the half-space `H_s` + strong convergence `F_p → I` as `ε → 0⁺`
  (Section 4.3): relates the half-space integral `∫_0^∞ (-a₀(H_s) + a_corr(ε, H_s)) ds` to
  the tangential integral of the concrete 1D reflected convolution diagonal `∫_0^∞ r_p^{*m}(2s) ds`,
  and uniformly bounds the correction half-space integral in `ε > 0`. -/
  halfspace_fibre_limit : ∀ (m : ℕ), d < 2 * m → 2 ≤ m →
    Tendsto (fun ε : ℝ =>
      ∫ s in Set.Ioi (0 : ℝ),
        (-a0 m (halfSpace (dim_pos_of_two_le hd) s) +
          aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        ∫ p : Euc (d - 1), ∫ s in Set.Ioi (0 : ℝ), fibreKernelPow p m (2 * s)))
  halfspace_corr_bdd : ∀ (m : ℕ), d < 2 * m → 2 ≤ m →
    ∃ M_corr : ℝ, ∀ ε : ℝ, 0 < ε →
      (∫ s in Set.Ioi (0 : ℝ), aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) ≤ M_corr
  /-- Scalar Jensen on the spectral measure of `R` at eigenvectors of `A_V`: for every `C²`
  convex nondecreasing `φ : [0, 1] → ℝ` with `φ(0) = 0` and `φ(t) ≤ C t^m` (`m > d/2`),
  `Tr φ(A_V) ≤ |V| (2π)^{-d} ∫ φ((1 + |p|²)^{-1}) dp`. -/
  jensen_compression : ∀ (m : ℕ), d < 2 * m → 2 ≤ m → ∀ (h : ℝ), 0 < h →
    ∀ (φ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ 2 φ →
      φ 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv φ t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ deriv (deriv φ) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ C * t ^ m) →
      opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) φ ≤
        ENNReal.ofReal (vol (dilateSet h⁻¹ Ω) *
          ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, φ ((1 + ‖p‖ ^ 2)⁻¹)))

end NeumannPerim
