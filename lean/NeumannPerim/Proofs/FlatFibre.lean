-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Section 4.3: Flat Half-Space Fibre Calculations

Proved completely from Lean's three standard axioms (zero external hypotheses):
1. Properties of `κ(p) = √(1 + |p|²)` and the 1D free resolvent kernel `r_p(s) = e^{-κ|s|}/(2κ)`.
2. Exact integral `∫_{-∞}^∞ r_p(s) ds = κ⁻²` and by induction `∫_{-∞}^∞ r_p^{*m}(s) ds = κ^{-2m}`.
3. Evenness `r_p^{*m}(-s) = r_p^{*m}(s)` and the key half-space diagonal identity (Section 4.3):
   `∫_0^∞ r_p^{*m}(2s) ds = (1 / 4) * κ(p)^{-2m}`.
4. Explicit rank-one exterior operator identities:
   - `‖J_p‖_{HS}² = 1 / (8 κ²)`,
   - `2 J_p^* J_p` kernel equals the reflected kernel `r_p(s + t) = N_p(s, t) - A_p(s, t)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace NeumannPerim

/-! ## 1. Tangential frequency weight `κ(p)` and 1D kernel `r_p(s)` -/

theorem fibreKappa_pos {n : ℕ} (p : Euc n) : 0 < fibreKappa p := by
  unfold fibreKappa
  positivity

theorem one_le_fibreKappa {n : ℕ} (p : Euc n) : 1 ≤ fibreKappa p := by
  unfold fibreKappa
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])

theorem fibreKappa_sq {n : ℕ} (p : Euc n) : (fibreKappa p) ^ 2 = 1 + ‖p‖ ^ 2 := by
  unfold fibreKappa
  exact Real.sq_sqrt (by positivity)

theorem fibreKernel_nonneg {n : ℕ} (p : Euc n) (s : ℝ) : 0 ≤ fibreKernel p s := by
  unfold fibreKernel
  have hκ := fibreKappa_pos p
  positivity

theorem fibreKernel_even {n : ℕ} (p : Euc n) (s : ℝ) : fibreKernel p (-s) = fibreKernel p s := by
  unfold fibreKernel
  rw [abs_neg]

theorem integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a * s))) (Set.Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a * s))) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  simp only [mul_zero, Real.exp_zero, neg_div, one_div] at h
  simpa [neg_mul] using h

theorem integrable_fibreKernel {n : ℕ} (p : Euc n) : Integrable (fibreKernel p) := by
  have hκ := fibreKappa_pos p
  have hpos : IntegrableOn (fibreKernel p) (Set.Ioi 0) := by
    have heq : EqOn (fibreKernel p) (fun s => (2 * fibreKappa p)⁻¹ * Real.exp (-(fibreKappa p * s)))
        (Set.Ioi 0) := by
      intro s hs
      unfold fibreKernel
      rw [abs_of_pos hs, div_eq_inv_mul, neg_mul]
    have hcm : IntegrableOn (fun s => (2 * fibreKappa p)⁻¹ * Real.exp (-(fibreKappa p * s))) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hκ).const_mul _
    exact hcm.congr_fun heq.symm measurableSet_Ioi
  have hneg : IntegrableOn (fibreKernel p) (Set.Iic 0) := by
    have hcomp : IntegrableOn (fun s => fibreKernel p (-s)) (Set.Ici 0) := by
      have hpos' : IntegrableOn (fibreKernel p) (Set.Ici 0) :=
        hpos.congr_set_ae Ioi_ae_eq_Ici.symm
      exact hpos'.congr_fun (fun s _ => (fibreKernel_even p s).symm) measurableSet_Ici
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fibreKernel p) (s := Set.Iic 0)
    have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext s; simp
    rw [hpre] at h1
    exact h1.mp hcomp
  have hunion : IntegrableOn (fibreKernel p) (Set.Iic 0 ∪ Set.Ioi 0) := hneg.union hpos
  rw [Set.Iic_union_Ioi, integrableOn_univ] at hunion
  exact hunion

theorem integral_fibreKernel {n : ℕ} (p : Euc n) :
    (∫ s : ℝ, fibreKernel p s) = (fibreKappa p) ^ (-2 : ℝ) := by
  have hκ := fibreKappa_pos p
  have hpos_int : (∫ s in Set.Ioi (0 : ℝ), fibreKernel p s) = (2 * (fibreKappa p) ^ 2)⁻¹ := by
    have heq : EqOn (fibreKernel p) (fun s => (2 * fibreKappa p)⁻¹ * Real.exp (-(fibreKappa p * s)))
        (Set.Ioi 0) := by
      intro s hs
      unfold fibreKernel
      rw [abs_of_pos hs, div_eq_inv_mul, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_exp_neg_mul_Ioi hκ]
    field_simp [hκ.ne']
  have hneg_int : (∫ s in Set.Iic (0 : ℝ), fibreKernel p s) =
      ∫ s in Set.Ioi (0 : ℝ), fibreKernel p s := by
    have h := integral_comp_neg_Ioi (f := fibreKernel p) 0
    simp only [neg_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => fibreKernel_even p s
  have hint := integrable_fibreKernel p
  have hunion : (∫ s : ℝ, fibreKernel p s) =
      (∫ s in Set.Iic (0 : ℝ), fibreKernel p s) + ∫ s in Set.Ioi (0 : ℝ), fibreKernel p s := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  rw [hunion, hneg_int, hpos_int]
  rw [Real.rpow_neg hκ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hκ.ne']
  ring

/-! ## 2. Convolution powers `r_p^{*m}`: nonnegativity, evenness, integrability, and exact mass -/

theorem fibreKernelPow_nonneg {n : ℕ} (p : Euc n) : ∀ (m : ℕ) (s : ℝ), 0 ≤ fibreKernelPow p m s
  | 0, _ => le_rfl
  | 1, s => fibreKernel_nonneg p s
  | m + 2, s => integral_nonneg fun t =>
      mul_nonneg (fibreKernelPow_nonneg p (m + 1) (s - t)) (fibreKernel_nonneg p t)

theorem fibreKernelPow_even {n : ℕ} (p : Euc n) :
    ∀ (m : ℕ) (s : ℝ), fibreKernelPow p m (-s) = fibreKernelPow p m s
  | 0, _ => rfl
  | 1, s => fibreKernel_even p s
  | m + 2, s => by
    change (∫ t : ℝ, fibreKernelPow p (m + 1) (-s - t) * fibreKernel p t) =
      ∫ t : ℝ, fibreKernelPow p (m + 1) (s - t) * fibreKernel p t
    rw [← integral_neg_eq_self (fun t : ℝ => fibreKernelPow p (m + 1) (-s - t) * fibreKernel p t)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have h1 : -s - -t = -(s - t) := by ring
    rw [h1, fibreKernelPow_even p (m + 1) (s - t), fibreKernel_even p t]

theorem measurable_fibreKernelPow {n : ℕ} (p : Euc n) :
    ∀ (m : ℕ), Measurable (fibreKernelPow p m)
  | 0 => measurable_const
  | 1 => by
      change Measurable (fibreKernel p)
      unfold fibreKernel; fun_prop
  | m + 2 => by
      have hm1 := measurable_fibreKernelPow p (m + 1)
      have hm2 : Measurable (fibreKernel p) := by unfold fibreKernel; fun_prop
      exact (((hm1.comp (measurable_fst.sub measurable_snd)).mul
        (hm2.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable

/-- Integrability and exact total integral `∫ r_p^{*m} = κ^{-2m}` by induction on `m ≥ 1`. -/
theorem integrable_and_integral_fibreKernelPow {n : ℕ} (p : Euc n) :
    ∀ (m : ℕ), 1 ≤ m →
      Integrable (fibreKernelPow p m) ∧
      (∫ s : ℝ, fibreKernelPow p m s) = (fibreKappa p) ^ (-(2 * (m : ℝ)))
  | 0, h => absurd h (by omega)
  | 1, _ => by
    refine ⟨integrable_fibreKernel p, ?_⟩
    change (∫ s : ℝ, fibreKernel p s) = (fibreKappa p) ^ (-(2 * ((1 : ℕ) : ℝ)))
    rw [integral_fibreKernel p]
    norm_num
  | m + 2, _ => by
    have hκ := fibreKappa_pos p
    have ⟨ih_int, ih_val⟩ := integrable_and_integral_fibreKernelPow p (m + 1) (by omega)
    have hg_int := integrable_fibreKernel p
    have hm_prod : AEStronglyMeasurable
        (fun q : ℝ × ℝ => fibreKernelPow p (m + 1) (q.1 - q.2) * fibreKernel p q.2)
        (volume.prod volume) :=
      (((measurable_fibreKernelPow p (m + 1)).comp (measurable_fst.sub measurable_snd)).mul
        ((measurable_fibreKernelPow p 1).comp measurable_snd)).aestronglyMeasurable
    have hprod : Integrable (fun q : ℝ × ℝ => fibreKernelPow p (m + 1) (q.1 - q.2) * fibreKernel p q.2)
        (volume.prod volume) := by
      rw [integrable_prod_iff' hm_prod]
      refine ⟨Eventually.of_forall fun t => by dsimp only; exact (ih_int.comp_sub_right t).mul_const _, ?_⟩
      have heq : (fun t : ℝ => ∫ s : ℝ, ‖fibreKernelPow p (m + 1) ((s, t).1 - (s, t).2) * fibreKernel p (s, t).2‖) =
          fun t => (∫ u : ℝ, ‖fibreKernelPow p (m + 1) u‖) * ‖fibreKernel p t‖ := by
        ext t
        dsimp only
        simp_rw [norm_mul]
        rw [integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (fun u => ‖fibreKernelPow p (m + 1) u‖) t
      rw [heq]
      exact hg_int.norm.const_mul _
    refine ⟨hprod.integral_prod_left, ?_⟩
    change (∫ s : ℝ, ∫ t : ℝ, fibreKernelPow p (m + 1) (s - t) * fibreKernel p t) = _
    rw [integral_integral_swap hprod]
    have hinner : ∀ t : ℝ,
        (∫ s : ℝ, fibreKernelPow p (m + 1) (s - t) * fibreKernel p t) =
        (∫ u : ℝ, fibreKernelPow p (m + 1) u) * fibreKernel p t := by
      intro t
      rw [integral_mul_const, integral_sub_right_eq_self]
    simp_rw [hinner, integral_const_mul, ih_val, integral_fibreKernel p]
    rw [← Real.rpow_add hκ]
    congr 1
    push_cast
    ring

/-- **Key Section 4.3 half-space diagonal identity**:
`∫_0^∞ r_p^{*m}(2s) ds = (1/4) κ(p)^{-2m}` for every `m ≥ 1` and `p ∈ ℝ^{d-1}`. -/
theorem fibreKernelPow_diagonal_integral {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (p : Euc n) :
    (∫ s in Set.Ioi (0 : ℝ), fibreKernelPow p m (2 * s)) =
      (1 / 4 : ℝ) * (fibreKappa p) ^ (-(2 * (m : ℝ))) := by
  have ⟨hint, htot⟩ := integrable_and_integral_fibreKernelPow p m hm
  have h1 : (∫ s in Set.Ioi (0 : ℝ), fibreKernelPow p m (2 * s)) =
      (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), fibreKernelPow p m u := by
    have hsmul := integral_comp_mul_left_Ioi (g := fibreKernelPow p m) (a := (0 : ℝ))
      (hb := (by norm_num : (0 : ℝ) < 2))
    simp only [mul_zero, smul_eq_mul] at hsmul
    rw [hsmul, one_div]
  have hneg : (∫ u in Set.Iic (0 : ℝ), fibreKernelPow p m u) =
      ∫ u in Set.Ioi (0 : ℝ), fibreKernelPow p m u := by
    have h := integral_comp_neg_Ioi (f := fibreKernelPow p m) 0
    simp only [neg_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => fibreKernelPow_even p m u
  have hunion : (∫ u : ℝ, fibreKernelPow p m u) =
      (∫ u in Set.Iic (0 : ℝ), fibreKernelPow p m u) +
      ∫ u in Set.Ioi (0 : ℝ), fibreKernelPow p m u := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  rw [hneg] at hunion
  rw [h1]
  linarith

/-! ## 3. Explicit rank-one exterior operator identities of Section 4.3 -/

private theorem integral_exp_sq_Iio {n : ℕ} (p : Euc n) :
    (∫ t in Set.Iio (0 : ℝ), (Real.exp (fibreKappa p * t) / (2 * fibreKappa p)) ^ 2) =
      (8 * (fibreKappa p) ^ 3)⁻¹ := by
  have hκ := fibreKappa_pos p
  have h2κ : 0 < 2 * fibreKappa p := by positivity
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  have hcomp := integral_comp_neg_Ioi
    (f := fun t : ℝ => (Real.exp (fibreKappa p * t) / (2 * fibreKappa p)) ^ 2) 0
  simp only [neg_zero] at hcomp
  rw [← hcomp]
  have heq : EqOn (fun t : ℝ => (Real.exp (fibreKappa p * (-t)) / (2 * fibreKappa p)) ^ 2)
      (fun t : ℝ => (4 * (fibreKappa p) ^ 2)⁻¹ * Real.exp (-(2 * fibreKappa p * t))) (Set.Ioi 0) := by
    intro t _
    dsimp only
    rw [div_pow, ← Real.exp_natCast_mul]
    have hexp : (2 : ℕ) * (fibreKappa p * -t) = -(2 * fibreKappa p * t) := by push_cast; ring
    rw [hexp, div_eq_inv_mul]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_exp_neg_mul_Ioi h2κ]
  field_simp [hκ.ne']
  ring

/-- Exact Hilbert–Schmidt norm squared of the rank-one fibre operator `J_p`:
`‖J_p‖_{HS}² = (1 + |p|² + κ²) * (∫_{t < 0} (e^{κ t}/(2κ))² dt) * (∫_{s > 0} e^{-2κ s} ds) = 1 / (8 κ²)`. -/
theorem fibre_rank_one_hs_norm_sq {n : ℕ} (p : Euc n) :
    (1 + ‖p‖ ^ 2 + (fibreKappa p) ^ 2) *
      (∫ t in Set.Iio (0 : ℝ), (Real.exp (fibreKappa p * t) / (2 * fibreKappa p)) ^ 2) *
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * fibreKappa p * s))) =
      1 / (8 * (fibreKappa p) ^ 2) := by
  have hκ := fibreKappa_pos p
  have h2κ : 0 < 2 * fibreKappa p := by positivity
  have hvec : 1 + ‖p‖ ^ 2 + (fibreKappa p) ^ 2 = 2 * (fibreKappa p) ^ 2 := by
    rw [fibreKappa_sq]; ring
  rw [hvec, integral_exp_sq_Iio p, integral_exp_neg_mul_Ioi h2κ]
  field_simp [hκ.ne']

/-- Kernel of `2 J_p^* J_p` on the positive half-line `(s, t > 0)` equals the reflected
Neumann resolvent kernel `r_p(s + t) = N_p(s, t) - A_p(s, t)` (Section 4.3, L264). -/
theorem fibre_reflection_kernel_eq {n : ℕ} (p : Euc n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    2 * ((1 + ‖p‖ ^ 2 + (fibreKappa p) ^ 2) *
      (∫ u in Set.Iio (0 : ℝ), (Real.exp (fibreKappa p * u) / (2 * fibreKappa p)) ^ 2)) *
      (Real.exp (-(fibreKappa p * s)) * Real.exp (-(fibreKappa p * t))) =
      fibreKernel p (s + t) := by
  have hκ := fibreKappa_pos p
  have hvec : 1 + ‖p‖ ^ 2 + (fibreKappa p) ^ 2 = 2 * (fibreKappa p) ^ 2 := by
    rw [fibreKappa_sq]; ring
  rw [hvec, integral_exp_sq_Iio p, ← Real.exp_add]
  unfold fibreKernel
  rw [abs_of_pos (add_pos hs ht)]
  have hexp : -(fibreKappa p * s) + -(fibreKappa p * t) = -(fibreKappa p) * (s + t) := by ring
  rw [hexp]
  field_simp [hκ.ne']
  ring

end NeumannPerim
