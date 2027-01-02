-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
public import NeumannPerim.Proofs.LocalFormula
public import NeumannPerim.Proofs.FlatFibre

/-!
# Section 4: Iterated Boundary Limit for Powers of the Comparison Operator (Eq. (4.1))

Combines Lemma 2.1 (`lemma_local`) and Section 4.3 (`fibreKernelPow_diagonal_integral`)
to prove the iterated boundary limit (4.1) for every integer `m > d / 2`, `m ≥ 2`:
`lim_{ε → 0⁺} lim_{h → 0⁺} h^{d-1} (Tr T_{h⁻¹ Ω}^m - |h⁻¹ Ω| (2π)^{-d} ∫ (1+|p|²)^{-m} dp)`
`= (Per(Ω) / 4) (2π)^{-(d-1)} ∫_{ℝ^{d-1}} (1 + |p|²)^{-m} dp`,
together with the two finite boundary-scale limits controlling the compression and correction errors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace NeumannPerim

/-- Volume integral `V_m = (2π)^{-d} ∫_{ℝ^d} (1 + |p|²)^{-m} dp`. -/
def resolventVolConst (d m : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * ∫ p : Euc d, (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))

/-- Tangential boundary integral `B_m = (2π)^{-(d-1)} ∫_{ℝ^{d-1}} (1 + |p|²)^{-m} dp`. -/
def resolventBoundaryConst (d m : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) * ∫ p : Euc (d - 1), (1 + ‖p‖ ^ 2) ^ (-(m : ℝ))

/-- Limit of the compression deficit `h^{d-1} (|h⁻¹ Ω| V_m - Tr A_{h⁻¹ Ω}^m)` as `h → 0⁺`,
by Lemma 2.1 (`lemma_local`). -/
theorem compression_power_limit {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    {m : ℕ} (hm_d : d < 2 * m) (hm2 : 2 ≤ m) :
    Tendsto
      (fun h : ℝ =>
        h ^ ((d : ℝ) - 1) *
          (vol (dilateSet h⁻¹ Ω) * resolventVolConst d m -
            (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s))) := by
  have hloc := lemma_local hd (hBG.a0_rot m hm_d hm2) (hBG.a0_cont m hm_d hm2)
    (hBG.a0_maj m hm_d hm2) hΩ.1.measurableSet hΩ.2.2 hΩ_per hBV
  refine hloc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  unfold resolventVolConst
  rw [hBG.a0_trace_eq m hm_d hm2 h hh]

/-- Limit of the boundary correction `h^{d-1} (Tr T_{h⁻¹ Ω}^m - Tr A_{h⁻¹ Ω}^m)` as `h → 0⁺`
for fixed `ε > 0`, by Lemma 2.1 (`lemma_local`). -/
theorem correction_power_limit {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    {m : ℕ} (hm_d : d < 2 * m) (hm2 : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun h : ℝ =>
        h ^ ((d : ℝ) - 1) *
          ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ m)).toReal -
            (opSpecTrace (A_on (measurableSet_dilateSet_inv h hΩ.1)) (fun t => t ^ m)).toReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s))) := by
  have hloc := lemma_local hd (hBG.aCorr_rot m hm_d hm2 ε hε) (hBG.aCorr_cont m hm_d hm2 ε hε)
    (hBG.aCorr_maj m hm_d hm2 ε hε) hΩ.1.measurableSet hΩ.2.2 hΩ_per hBV
  refine hloc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [hBG.aCorr_trace_eq m hm_d hm2 ε h hε hh]

/-- Inner `h → 0⁺` limit (eq. (4.3) of the paper) for fixed `ε > 0`:
`lim_{h → 0⁺} h^{d-1} (Tr T_{h⁻¹ Ω}^m - |h⁻¹ Ω| V_m) = Per(Ω) ∫_0^∞ (-a₀(H_s) + a_corr(ε, H_s)) ds`. -/
theorem power_inner_limit {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    {m : ℕ} (hm_d : d < 2 * m) (hm2 : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun h : ℝ =>
        h ^ ((d : ℝ) - 1) *
          ((opSpecTrace (T_on (measurableSet_dilateSet_inv h hΩ.1) (hBG.heatOp ε)) (fun t => t ^ m)).toReal -
            vol (dilateSet h⁻¹ Ω) * resolventVolConst d m))
      (𝓝[>] (0 : ℝ))
      (𝓝 (perReal Ω *
        ∫ s in Set.Ioi (0 : ℝ),
          (-hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) +
            hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)))) := by
  have h1 := correction_power_limit hd hΩ hΩ_per hBV hBG hm_d hm2 hε
  have h2 := compression_power_limit hd hΩ hΩ_per hBV hBG hm_d hm2
  have hsub := h1.sub h2
  have hint0 := integrableOn_halfSpace_of_localMajorant (dim_pos_of_two_le hd)
    (hBG.a0_cont m hm_d hm2) (hBG.a0_maj m hm_d hm2)
  have hintC := integrableOn_halfSpace_of_localMajorant (dim_pos_of_two_le hd)
    (hBG.aCorr_cont m hm_d hm2 ε hε) (hBG.aCorr_maj m hm_d hm2 ε hε)
  have hint_eq :
      (∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) -
      (∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s)) =
      ∫ s in Set.Ioi (0 : ℝ),
        (-hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) +
          hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) := by
    rw [show (fun s : ℝ => -hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) +
          hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) =
        fun s => hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s) -
          hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) by funext s; ring,
      integral_sub hintC hint0]
  have hrhs : perReal Ω * (∫ s in Set.Ioi (0 : ℝ), hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) -
      perReal Ω * (∫ s in Set.Ioi (0 : ℝ), hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s)) =
      perReal Ω *
        ∫ s in Set.Ioi (0 : ℝ),
          (-hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) +
            hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)) := by
    rw [← mul_sub, hint_eq]
  rw [hrhs] at hsub
  refine hsub.congr fun h => ?_
  ring

/-- **Section 4, Equation (4.1)**: The half-space limit tends as `ε → 0⁺` to
`(Per(Ω) / 4) * (2π)^{-(d-1)} ∫_{ℝ^{d-1}} (1 + |p|²)^{-m} dp`, proved by evaluating the
1D fibre diagonal integral `∫_0^∞ r_p^{*m}(2s) ds = (1/4) κ(p)^{-2m}` in `FlatFibre.lean`. -/
theorem power_outer_limit {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω)
    (hBG : ResolventSpectralBackground hd hΩ)
    {m : ℕ} (hm_d : d < 2 * m) (hm2 : 2 ≤ m) :
    Tendsto
      (fun ε : ℝ =>
        perReal Ω *
          ∫ s in Set.Ioi (0 : ℝ),
            (-hBG.a0 m (halfSpace (dim_pos_of_two_le hd) s) +
              hBG.aCorr m ε (halfSpace (dim_pos_of_two_le hd) s)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((perReal Ω / 4) * resolventBoundaryConst d m)) := by
  have hfib := hBG.halfspace_fibre_limit m hm_d hm2
  have heval : (∫ p : Euc (d - 1), ∫ s in Set.Ioi (0 : ℝ), fibreKernelPow p m (2 * s)) =
      (1 / 4 : ℝ) * ∫ p : Euc (d - 1), (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) := by
    have hpt : ∀ p : Euc (d - 1),
        (∫ s in Set.Ioi (0 : ℝ), fibreKernelPow p m (2 * s)) =
        (1 / 4 : ℝ) * (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)) := by
      intro p
      rw [fibreKernelPow_diagonal_integral m (by omega) p]
      congr 1
      have hpos : (0 : ℝ) < 1 + ‖p‖ ^ 2 := by positivity
      have hκ : fibreKappa p = (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ) := by
        unfold fibreKappa; rw [Real.sqrt_eq_rpow]
      rw [hκ, ← Real.rpow_mul hpos.le]
      congr 1
      ring
    simp_rw [hpt, integral_const_mul]
  rw [heval] at hfib
  have hmul := hfib.const_mul (perReal Ω)
  have hrhs : perReal Ω * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
      ((1 / 4 : ℝ) * ∫ p : Euc (d - 1), (1 + ‖p‖ ^ 2) ^ (-(m : ℝ)))) =
      (perReal Ω / 4) * resolventBoundaryConst d m := by
    unfold resolventBoundaryConst
    ring
  rwa [hrhs] at hmul

end NeumannPerim
