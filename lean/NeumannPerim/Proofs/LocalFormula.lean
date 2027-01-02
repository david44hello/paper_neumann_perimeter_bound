-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic
public import NeumannPerim.Proofs.Perimeter
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 2.1: Local Integration Formula at the Reduced Boundary

Proves Lemma 2.1 (`lemma_local`) of the paper from `DeGiorgiBlowUpData` (`[BV, p. 21]`,
`[Galerne, 2011]`):
For every rotation-invariant, locally-`L¹`-continuous observable `a(V)` dominated by
`b(V) = ∫_{Vᶜ} k(z) dz` with `k > 0` a.e. and `∫ (1 + |z|) k(z) dz < ∞`, and any measurable
finite-volume finite-perimeter set `Ω ⊂ ℝ^d` (`d ≥ 2`),
`lim_{h → 0⁺} h^{d-1} ∫_{h⁻¹ Ω} a(h⁻¹ Ω - x) dx = Per(Ω) ∫_0^∞ a(H_s) ds`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace NeumannPerim

/-! ## 1. Householder reflection taking `-e_{d-1}` to any unit vector `n` -/

private lemma householder_norm_alg {a b c : ℝ} (hc : c ≠ 0) :
    a - 2 * (2 * b / c * b) + (2 * b / c) ^ 2 * c = a := by
  field_simp [hc]; ring

/-- Householder reflection across the hyperplane orthogonal to `v ≠ 0`. -/
def householder {d : ℕ} (v : Euc d) (hv : v ≠ 0) : Euc d ≃ₗᵢ[ℝ] Euc d := by
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let f : Euc d → Euc d := fun x => x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
  have hf_add : ∀ x y : Euc d, f (x + y) = f x + f y := fun x y => by
    simp only [f, inner_add_left, mul_add, add_div, add_smul]; abel
  have hf_smul : ∀ (c : ℝ) (x : Euc d), f (c • x) = c • f x := fun c x => by
    simp only [f, inner_smul_left, RCLike.conj_to_real]
    rw [smul_sub, smul_smul]; congr 2; ring
  have hf_inner : ∀ x : Euc d, inner ℝ (f x) v = -inner ℝ x v := fun x => by
    simp only [f, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h1 : 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2 = 2 * inner ℝ x v := div_mul_cancel₀ _ hvn
    linarith
  have hf_inv : ∀ x : Euc d, f (f x) = x := fun x => by
    simp only [f, hf_inner x]
    have : 2 * -inner ℝ x v / ‖v‖ ^ 2 = -(2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
    rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ x : Euc d, ‖f x‖ = ‖x‖ := fun x => by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [f]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
      exact householder_norm_alg (a := ‖x‖ ^ 2) (b := inner ℝ x v) (c := ‖v‖ ^ 2) hvn
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  exact
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      norm_map' := hf_norm }

/-- Given any unit vector `n : Euc d` (`0 < d`), there exists a linear isometry `U : Euc d ≃ₗᵢ[ℝ] Euc d`
mapping `-e_{d-1}` to `n`. -/
theorem exists_isometry_neg_last_eq {d : ℕ} (hd : 0 < d) {n : Euc d} (hn : ‖n‖ = 1) :
    ∃ U : Euc d ≃ₗᵢ[ℝ] Euc d, U (-EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ 1) = n := by
  let e : Euc d := -EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ 1
  have he : ‖e‖ = 1 := by
    simp only [e, norm_neg, PiLp.norm_single, norm_one]
  by_cases hne : n = e
  · exact ⟨LinearIsometryEquiv.refl ℝ (Euc d), hne.symm⟩
  · have hv : n - e ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨householder (n - e) hv, ?_⟩
    change e - (2 * inner ℝ e (n - e) / ‖n - e‖ ^ 2) • (n - e) = n
    have hnsq : ‖n - e‖ ^ 2 = 2 - 2 * inner ℝ e n := by
      rw [norm_sub_sq_real, hn, he, real_inner_comm n e]; ring
    have hne_pos : ‖n - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hcoeff : 2 * inner ℝ e (n - e) / ‖n - e‖ ^ 2 = -1 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he, hnsq]
      have hden : (2 - 2 * inner ℝ e n : ℝ) ≠ 0 := by rwa [← hnsq]
      have hden1 : (1 - inner ℝ e n : ℝ) ≠ 0 := by intro h; apply hden; linarith
      field_simp [hden, hden1]
      ring
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    abel

/-- Rotation invariance identifies `a {w | ⟨n, w⟩ < s}` with `a (halfSpace hd s)` for any unit `n`. -/
theorem a_halfSpace_eq_of_unit {d : ℕ} (hd : 0 < d) {a : Set (Euc d) → ℝ}
    (ha_rot : IsRotationInvariant a) {n : Euc d} (hn : ‖n‖ = 1) (s : ℝ) :
    a {w : Euc d | inner ℝ n w < s} = a (halfSpace hd s) := by
  obtain ⟨U, hU⟩ := exists_isometry_neg_last_eq hd hn
  have hpre : U ⁻¹' {w : Euc d | inner ℝ n w < s} = halfSpace hd s := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, halfSpace]
    rw [← hU, U.inner_map_map, inner_neg_left, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, neg_lt]
  have hmeas : MeasurableSet {w : Euc d | inner ℝ n w < s} :=
    (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [← hpre, ha_rot U _ hmeas]

/-- Volume of a slab `{w | a ≤ ⟨n, w⟩ ≤ b} ∩ B(0, R)` is bounded by `(2 R)^{d-1} * (b - a)`. -/
theorem volume_slab_inter_ball_le {d : ℕ} (hd : 0 < d) {n : Euc d} (hn : ‖n‖ = 1)
    {a b R : ℝ} (_hab : a ≤ b) (hR : 0 < R) :
    volume ({w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} ∩ Metric.ball (0 : Euc d) R) ≤
      ENNReal.ofReal ((2 * R) ^ (d - 1) * (b - a)) := by
  obtain ⟨U, hU⟩ := exists_isometry_neg_last_eq hd hn
  let i₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hpre : U ⁻¹' ({w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} ∩ Metric.ball (0 : Euc d) R) ⊆
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i : Fin d => if i = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R) := by
    intro w ⟨⟨ha, hb⟩, hball⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
    intro i
    change w i ∈ if i = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R
    by_cases hi : i = i₀
    · subst hi
      have hinner : inner ℝ n (U w) = -(w i₀) := by
        rw [← hU, U.inner_map_map, inner_neg_left, EuclideanSpace.inner_single_left]
        simp only [map_one, one_mul]
        rfl
      rw [hinner] at ha hb
      simp only [ite_true, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · simp only [hi, ite_false, mem_Icc]
      have hnorm : ‖w‖ < R := by
        have := Metric.mem_ball.mp hball
        simpa [dist_zero_right, U.norm_map] using this
      have habs : |w i| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      have hle : |w i| ≤ R := habs.trans hnorm.le
      exact abs_le.mp hle
  have hmeas_S : MeasurableSet
      ({w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} ∩ Metric.ball (0 : Euc d) R) := by
    have h1 : {w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} =
        {w : Euc d | a ≤ inner ℝ n w} ∩ {w : Euc d | inner ℝ n w ≤ b} := rfl
    rw [h1]
    exact ((isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet.inter
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet).inter
      Metric.isOpen_ball.measurableSet
  calc volume ({w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} ∩ Metric.ball (0 : Euc d) R)
      = volume (U ⁻¹' ({w : Euc d | a ≤ inner ℝ n w ∧ inner ℝ n w ≤ b} ∩ Metric.ball (0 : Euc d) R)) :=
        (hmp.measure_preimage hmeas_S.nullMeasurableSet).symm
    _ ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          Set.univ.pi (fun i : Fin d => if i = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R)) :=
        measure_mono hpre
    _ = ∏ i : Fin d, volume (if i = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R) := by
        rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
          (MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Icc).nullMeasurableSet]
        change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
    _ = ENNReal.ofReal ((2 * R) ^ (d - 1) * (b - a)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [ite_true, Real.volume_Icc, sub_neg_eq_add]
        have h1 : -a + b = b - a := by ring
        rw [h1]
        have hrest : ∏ x ∈ Finset.univ.erase i₀,
            volume (if x = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R) =
            ENNReal.ofReal ((2 * R) ^ (d - 1)) := by
          have hcongr : ∏ x ∈ Finset.univ.erase i₀,
              volume (if x = i₀ then Set.Icc (-b) (-a) else Set.Icc (-R) R) =
              ∏ _ ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * R) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            simp [Finset.ne_of_mem_erase hx, Real.volume_Icc, two_mul]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]
        rw [hrest, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

/-- Any affine hyperplane `{w | ⟨n, w⟩ = s}` (`‖n‖ = 1`) has Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {d : ℕ} (hd : 0 < d) {n : Euc d} (hn : ‖n‖ = 1) (s : ℝ) :
    volume {w : Euc d | inner ℝ n w = s} = 0 := by
  have hunion : {w : Euc d | inner ℝ n w = s} =
      ⋃ k : ℕ, {w : Euc d | s ≤ inner ℝ n w ∧ inner ℝ n w ≤ s} ∩ Metric.ball (0 : Euc d) (k + 1) := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hw
      obtain ⟨k, hk⟩ := exists_nat_gt ‖w‖
      exact ⟨k, ⟨hw.ge, hw.le⟩, by linarith⟩
    · rintro ⟨_, ⟨h1, h2⟩, _⟩
      exact le_antisymm h2 h1
  rw [hunion, measure_iUnion_null_iff]
  intro k
  have hle := volume_slab_inter_ball_le hd hn (le_rfl : s ≤ s) (by positivity : (0 : ℝ) < k + 1)
  simp only [sub_self, mul_zero, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle zero_le

/-! ## 2. Auxiliary majorant `b(V) = ∫_{Vᶜ} k` and normalized observable `g = clamp(a / b)` -/

/-- Majorant functional `b(V) = ∫_{Vᶜ} k(z) dz`. -/
def localB {d : ℕ} (k : Euc d → ℝ) (V : Set (Euc d)) : ℝ :=
  ∫ z in Vᶜ, k z

/-- Normalized observable `g(V) = clamp(a(V) / b(V), [-1, 1])` where `b(V) > 0`, and `0` otherwise. -/
def localG {d : ℕ} (a : Set (Euc d) → ℝ) (k : Euc d → ℝ) (V : Set (Euc d)) : ℝ :=
  max (-1 : ℝ) (min 1 (if 0 < localB k V then a V / localB k V else 0))

theorem integrable_k_of_localMajorant {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) : Integrable k := by
  refine ha_maj.2.2.1.mono' ha_maj.1.aestronglyMeasurable ?_
  filter_upwards [ha_maj.2.1] with z hz
  rw [Real.norm_of_nonneg hz.le]
  nlinarith [norm_nonneg z]

theorem integrable_norm_mul_k_of_localMajorant {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) : Integrable (fun z : Euc d => ‖z‖ * k z) := by
  refine ha_maj.2.2.1.mono' (continuous_norm.measurable.mul ha_maj.1).aestronglyMeasurable ?_
  filter_upwards [ha_maj.2.1] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) hz.le)]
  nlinarith

theorem localB_nonneg {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) (V : Set (Euc d)) : 0 ≤ localB k V := by
  unfold localB
  refine setIntegral_nonneg_of_ae ?_
  filter_upwards [ha_maj.2.1] with z hz
  exact hz.le

theorem abs_localG_le_one_all {d : ℕ} (a : Set (Euc d) → ℝ) (k : Euc d → ℝ) (V : Set (Euc d)) :
    |localG a k V| ≤ 1 := by
  unfold localG
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem localG_eq_div {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) {V : Set (Euc d)} (hV : MeasurableSet V)
    (hpos : 0 < localB k V) :
    localG a k V = a V / localB k V := by
  unfold localG
  simp only [hpos, ite_true]
  have habs : |a V / localB k V| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact ha_maj.2.2.2 V hV
  rw [abs_le] at habs
  rw [min_eq_right habs.2, max_eq_right habs.1]

theorem a_eq_localB_mul_localG {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) {V : Set (Euc d)} (hV : MeasurableSet V) :
    a V = localB k V * localG a k V := by
  by_cases hpos : 0 < localB k V
  · rw [localG_eq_div ha_maj hV hpos]
    field_simp [hpos.ne']
  · have hb0 : localB k V = 0 := le_antisymm (not_lt.mp hpos) (localB_nonneg ha_maj V)
    have ha0 : a V = 0 := abs_eq_zero.mp (le_antisymm ((ha_maj.2.2.2 V hV).trans hb0.le) (abs_nonneg _))
    rw [ha0, hb0, zero_mul]

/-- Strict positivity `0 < b({w | ⟨n, w⟩ < s})` for any unit vector `n` and `s ∈ ℝ`. -/
theorem localB_pos_of_halfSpace {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) {n : Euc d} (hn : ‖n‖ = 1) (s : ℝ) :
    0 < localB k {w : Euc d | inner ℝ n w < s} := by
  unfold localB
  have hint := integrable_k_of_localMajorant ha_maj
  let B : Set (Euc d) := Metric.ball ((s + 2) • n) 1
  have hsub : B ⊆ ({w : Euc d | inner ℝ n w < s})ᶜ := by
    intro w hw
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    have hdist : ‖w - (s + 2) • n‖ < 1 := Metric.mem_ball.mp hw
    have hcs : |inner ℝ n (w - (s + 2) • n)| ≤ 1 := by
      calc |inner ℝ n (w - (s + 2) • n)| ≤ ‖n‖ * ‖w - (s + 2) • n‖ := abs_real_inner_le_norm _ _
        _ = ‖w - (s + 2) • n‖ := by rw [hn, one_mul]
        _ ≤ 1 := hdist.le
    have hid : inner ℝ n (w - (s + 2) • n) = inner ℝ n w - (s + 2) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    rw [hid, abs_le] at hcs
    linarith
  have hB_pos : 0 < ∫ z in B, k z := by
    have hvol : 0 < volume B := Metric.measure_ball_pos volume _ one_pos
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (ha_maj.2.1.mono fun z hz => hz.le)) hint.integrableOn).mpr (by
        have hsup : volume (Function.support k ∩ B) = volume B := by
          refine measure_congr ?_
          filter_upwards [ha_maj.2.1] with z hz
          simp [Function.mem_support, hz.ne']
        rw [hsup]; exact hvol)
  have hle : ∫ z in B, k z ≤ ∫ z in ({w : Euc d | inner ℝ n w < s})ᶜ, k z :=
    setIntegral_mono_set hint.integrableOn
      (ae_restrict_of_ae (ha_maj.2.1.mono fun _ h => h.le)) (Eventually.of_forall hsub)
  linarith

/-- Continuity of `b(V) = ∫_{Vᶜ} k` under local `L¹` convergence of sets. -/
theorem localB_tendsto_of_localL1 {d : ℕ} {k : Euc d → ℝ} {a : Set (Euc d) → ℝ}
    (ha_maj : LocalMajorant k a) {V : ℝ → Set (Euc d)} {V₀ : Set (Euc d)}
    (hVm : ∀ h : ℝ, 0 < h → MeasurableSet (V h)) (hV₀ : MeasurableSet V₀)
    (hconv : TendstoLocalL1 V V₀) :
    Tendsto (fun h : ℝ => localB k (V h)) (𝓝[>] (0 : ℝ)) (𝓝 (localB k V₀)) := by
  have hint := integrable_k_of_localMajorant ha_maj
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : Tendsto (fun R : ℝ => ∫ z in (Metric.ball (0 : Euc d) R)ᶜ, k z) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Euc d, (0 : ℝ) := by simp
    rw [h0]
    have heq : (fun R : ℝ => ∫ z in (Metric.ball (0 : Euc d) R)ᶜ, k z) =
        fun R => ∫ z : Euc d, ((Metric.ball (0 : Euc d) R)ᶜ).indicator k z := by
      ext R; rw [integral_indicator Metric.isOpen_ball.measurableSet.compl]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖k z‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun R =>
        (hint.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
    · exact Eventually.of_forall fun R => Eventually.of_forall fun z => by
        by_cases hz : z ∈ (Metric.ball (0 : Euc d) R)ᶜ <;> simp [hz]
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      have hmem : z ∈ Metric.ball (0 : Euc d) R := by simpa [Metric.mem_ball] using hR
      have hnot : z ∉ (Metric.ball (0 : Euc d) R)ᶜ := fun h => h hmem
      simp [Set.indicator_of_notMem hnot]
  obtain ⟨R, hR_pos, hR_small⟩ : ∃ R : ℝ, 0 < R ∧ ∫ z in (Metric.ball (0 : Euc d) R)ᶜ, k z < ε / 3 := by
    have h1 := (Metric.tendsto_nhds.mp htail (ε / 3) (by positivity)).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨R, hR1, hR2⟩ := h1.exists
    refine ⟨R, hR2, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg_of_ae (ha_maj.2.1.mono fun _ h => h.le))] at hR1
    exact hR1
  have htrunc : Tendsto (fun M : ℝ => ∫ z in {z : Euc d | M < k z}, k z) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Euc d, (0 : ℝ) := by simp
    rw [h0]
    have heq : (fun M : ℝ => ∫ z in {z : Euc d | M < k z}, k z) =
        fun M => ∫ z : Euc d, ({z : Euc d | M < k z}).indicator k z := by
      ext M; rw [integral_indicator (measurableSet_lt measurable_const ha_maj.1)]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖k z‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun M =>
        (hint.aestronglyMeasurable.indicator (measurableSet_lt measurable_const ha_maj.1))
    · exact Eventually.of_forall fun M => Eventually.of_forall fun z => by
        by_cases hz : M < k z <;> simp [hz]
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (k z)] with M hM
      have hnot : z ∉ {w : Euc d | M < k w} := not_lt.mpr hM.le
      simp [Set.indicator_of_notMem hnot]
  obtain ⟨M, hM_pos, hM_small⟩ : ∃ M : ℝ, 0 < M ∧ ∫ z in {z : Euc d | M < k z}, k z < ε / 3 := by
    have h1 := (Metric.tendsto_nhds.mp htrunc (ε / 3) (by positivity)).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨M, hM1, hM2⟩ := h1.exists
    refine ⟨M, hM2, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg_of_ae (ha_maj.2.1.mono fun _ h => h.le))] at hM1
    exact hM1
  have hvol_ev := (hconv R hR_pos).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < ε / (3 * M) by positivity)))
  filter_upwards [self_mem_nhdsWithin, hvol_ev] with h hh hvol_lt
  rw [Real.dist_eq]
  have hdiff : |localB k (V h) - localB k V₀| ≤ ∫ z in symmDiff (V h) V₀, k z := by
    unfold localB
    have h1 : (∫ z in (V h)ᶜ, k z) - (∫ z in V₀ᶜ, k z) =
        ∫ z : Euc d, (((V h)ᶜ).indicator k z - (V₀ᶜ).indicator k z) := by
      rw [integral_sub (hint.indicator (hVm h hh).compl) (hint.indicator hV₀.compl),
        integral_indicator (hVm h hh).compl, integral_indicator hV₀.compl]
    rw [h1]
    calc |∫ z : Euc d, (((V h)ᶜ).indicator k z - (V₀ᶜ).indicator k z)|
        ≤ ∫ z : Euc d, |((V h)ᶜ).indicator k z - (V₀ᶜ).indicator k z| := abs_integral_le_integral_abs
      _ ≤ ∫ z : Euc d, (symmDiff (V h) V₀).indicator k z := by
          refine integral_mono_ae
            (((hint.indicator (hVm h hh).compl).sub (hint.indicator hV₀.compl)).abs)
            (hint.indicator ((hVm h hh).symmDiff hV₀)) ?_
          filter_upwards [ha_maj.2.1] with z hz
          by_cases h1 : z ∈ V h <;> by_cases h2 : z ∈ V₀ <;>
            simp [h1, h2, mem_symmDiff, abs_of_pos hz]
      _ = ∫ z in symmDiff (V h) V₀, k z := integral_indicator ((hVm h hh).symmDiff hV₀)
  let E := symmDiff (V h) V₀ ∩ Metric.ball (0 : Euc d) R
  have hE_meas : MeasurableSet E := ((hVm h hh).symmDiff hV₀).inter Metric.isOpen_ball.measurableSet
  have hsplit : ∫ z in symmDiff (V h) V₀, k z ≤
      (∫ z in E, k z) + (∫ z in (Metric.ball (0 : Euc d) R)ᶜ, k z) := by
    rw [← integral_indicator ((hVm h hh).symmDiff hV₀),
      ← integral_indicator hE_meas,
      ← integral_indicator Metric.isOpen_ball.measurableSet.compl,
      ← integral_add (hint.indicator hE_meas) (hint.indicator Metric.isOpen_ball.measurableSet.compl)]
    refine integral_mono_ae (hint.indicator ((hVm h hh).symmDiff hV₀))
      ((hint.indicator hE_meas).add (hint.indicator Metric.isOpen_ball.measurableSet.compl)) ?_
    filter_upwards [ha_maj.2.1] with z hz
    by_cases hsd : z ∈ symmDiff (V h) V₀ <;> by_cases hB : z ∈ Metric.ball (0 : Euc d) R
    · have hE : z ∈ E := ⟨hsd, hB⟩
      have hBc : z ∉ (Metric.ball (0 : Euc d) R)ᶜ := fun hc => hc hB
      simp [Set.indicator_of_mem hsd, Set.indicator_of_mem hE, Set.indicator_of_notMem hBc]
    · have hE : z ∉ E := fun h => hB h.2
      have hBc : z ∈ (Metric.ball (0 : Euc d) R)ᶜ := hB
      simp [Set.indicator_of_mem hsd, Set.indicator_of_notMem hE, Set.indicator_of_mem hBc]
    · have hE : z ∉ E := fun h => hsd h.1
      have hBc : z ∉ (Metric.ball (0 : Euc d) R)ᶜ := fun hc => hc hB
      simp [Set.indicator_of_notMem hsd, Set.indicator_of_notMem hE, Set.indicator_of_notMem hBc]
    · have hE : z ∉ E := fun h => hsd h.1
      have hBc : z ∈ (Metric.ball (0 : Euc d) R)ᶜ := hB
      simp [Set.indicator_of_notMem hsd, Set.indicator_of_notMem hE, Set.indicator_of_mem hBc, hz.le]
  have hE_fin : volume E < ⊤ := hvol_lt.trans ENNReal.ofReal_lt_top
  have hE_bound : ∫ z in E, k z ≤ M * (volume E).toReal + ∫ z in {z : Euc d | M < k z}, k z := by
    have hpw : ∀ᵐ z ∂(volume.restrict E),
        k z ≤ M + ({z : Euc d | M < k z}).indicator k z := by
      filter_upwards [ae_restrict_of_ae ha_maj.2.1] with z hz
      by_cases hM : M < k z
      · have hmem : z ∈ {w : Euc d | M < k w} := hM
        rw [Set.indicator_of_mem hmem]; linarith
      · have hnot : z ∉ {w : Euc d | M < k w} := hM
        rw [Set.indicator_of_notMem hnot]; linarith [not_lt.mp hM]
    calc ∫ z in E, k z
        ≤ ∫ z in E, (M + ({z : Euc d | M < k z}).indicator k z) :=
          integral_mono_ae hint.integrableOn
            ((integrableOn_const hE_fin.ne).add (hint.indicator (measurableSet_lt measurable_const ha_maj.1)).integrableOn) hpw
      _ = (∫ _ in E, M) + ∫ z in E, ({z : Euc d | M < k z}).indicator k z :=
          integral_add (integrableOn_const hE_fin.ne)
            (hint.indicator (measurableSet_lt measurable_const ha_maj.1)).integrableOn
      _ = M * (volume E).toReal + ∫ z in E, ({z : Euc d | M < k z}).indicator k z := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ M * (volume E).toReal + ∫ z : Euc d, ({z : Euc d | M < k z}).indicator k z := by
          refine add_le_add le_rfl (setIntegral_le_integral
            (hint.indicator (measurableSet_lt measurable_const ha_maj.1)) ?_)
          filter_upwards [ha_maj.2.1] with z hz
          by_cases hM : M < k z
          · rw [Set.indicator_of_mem (show z ∈ {w : Euc d | M < k w} from hM)]; exact hz.le
          · rw [Set.indicator_of_notMem (show z ∉ {w : Euc d | M < k w} from hM)]; simp
      _ = M * (volume E).toReal + ∫ z in {z : Euc d | M < k z}, k z := by
          rw [integral_indicator (measurableSet_lt measurable_const ha_maj.1)]
  have hvol_real : (volume E).toReal < ε / (3 * M) :=
    ((ENNReal.toReal_lt_toReal hE_fin.ne ENNReal.ofReal_ne_top).mpr hvol_lt).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hMvol : M * (volume E).toReal < ε / 3 := by
    have := mul_lt_mul_of_pos_left hvol_real hM_pos
    calc M * (volume E).toReal < M * (ε / (3 * M)) := this
      _ = ε / 3 := by field_simp [hM_pos.ne']
  linarith

/-! ## 3. Shift of local `L¹` convergence and continuity/measurability helpers -/

theorem tendsto_localL1_shift {d : ℕ} {Ω H₀ : Set (Euc d)} {y z : Euc d} {t : ℝ}
    (hconv : TendstoLocalL1 (fun h => dilateSet h⁻¹ (shiftSet Ω y)) H₀) :
    TendstoLocalL1
      (fun h => dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z)))
      ((fun w : Euc d => w - t • z) ⁻¹' H₀) := by
  intro R hR
  have hR' : 0 < R + ‖t • z‖ := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hconv (R + ‖t • z‖) hR')
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hset : dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z)) =
      (fun w : Euc d => w - t • z) ⁻¹' (dilateSet h⁻¹ (shiftSet Ω y)) := by
    ext w
    simp only [dilateSet, shiftSet, mem_preimage, mem_ofPred_eq, inv_inv]
    have heq : y - (t * h) • z + h • w = y + h • (w - t • z) := by
      rw [smul_sub, smul_smul, mul_comm h t]; abel
    rw [heq]
  rw [hset]
  have hsub : (symmDiff ((fun w : Euc d => w - t • z) ⁻¹' dilateSet h⁻¹ (shiftSet Ω y))
      ((fun w : Euc d => w - t • z) ⁻¹' H₀)) ∩ Metric.ball (0 : Euc d) R ⊆
      (fun w : Euc d => w - t • z) ⁻¹'
        (symmDiff (dilateSet h⁻¹ (shiftSet Ω y)) H₀ ∩ Metric.ball (0 : Euc d) (R + ‖t • z‖)) := by
    intro w ⟨hw1, hw2⟩
    refine ⟨?_, ?_⟩
    · simpa [mem_symmDiff] using hw1
    · simp only [Metric.mem_ball, dist_zero_right] at hw2 ⊢
      calc ‖w - t • z‖ ≤ ‖w‖ + ‖t • z‖ := norm_sub_le w (t • z)
        _ < R + ‖t • z‖ := by linarith
  refine (measure_mono hsub).trans ?_
  have hsub_eq : (fun w : Euc d => w - t • z) = fun w => w + -(t • z) := funext fun w => sub_eq_add_neg w (t • z)
  rw [hsub_eq, measure_preimage_add_right]

theorem continuous_shift_of_locallyL1Continuous {d : ℕ} {a : Set (Euc d) → ℝ}
    (ha_cont : IsLocallyL1Continuous a) {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_vol : volume Ω < ⊤) (hΩ_per : HasFinitePerimeter Ω) {h : ℝ} (hh : 0 < h) :
    Continuous (fun u : Euc d => a (dilateSet h⁻¹ (shiftSet Ω u))) := by
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  let V : ℝ → Set (Euc d) := fun r => dilateSet h⁻¹ (shiftSet Ω (u (Nat.floor r⁻¹)))
  let V₀ : Set (Euc d) := dilateSet h⁻¹ (shiftSet Ω u₀)
  have hVm : ∀ r : ℝ, 0 < r → MeasurableSet (V r) := fun r _ =>
    ((hΩ_meas.preimage (measurable_const.add measurable_id)).preimage
      (measurable_const_smul (h⁻¹)⁻¹))
  have hV₀ : MeasurableSet V₀ :=
    ((hΩ_meas.preimage (measurable_const.add measurable_id)).preimage
      (measurable_const_smul (h⁻¹)⁻¹))
  have hL1 : TendstoLocalL1 V V₀ := by
    intro R _
    have hupper : Tendsto (fun r : ℝ => ENNReal.ofReal (h⁻¹ ^ d) *
        ENNReal.ofReal (2 * ‖u (Nat.floor r⁻¹) - u₀‖ * perReal Ω)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hfloor : Tendsto (fun r : ℝ => Nat.floor r⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
        rw [tendsto_atTop]
        intro N
        filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (N : ℝ))] with r hr
        exact Nat.le_floor hr
      have hu_comp : Tendsto (fun r : ℝ => ‖u (Nat.floor r⁻¹) - u₀‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp (hu.comp hfloor))
      have hreal : Tendsto (fun r : ℝ => 2 * ‖u (Nat.floor r⁻¹) - u₀‖ * perReal Ω) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := (hu_comp.const_mul 2).mul_const (perReal Ω)
        simpa using h1
      have hof : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * ‖u (Nat.floor r⁻¹) - u₀‖ * perReal Ω))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
        rw [ENNReal.ofReal_zero] at h0
        exact h0
      have h1 := ENNReal.Tendsto.const_mul hof (a := ENNReal.ofReal (h⁻¹ ^ d)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun r => ?_)
    refine (measure_mono inter_subset_left).trans ?_
    have hsymm : symmDiff (V r) V₀ =
        dilateSet h⁻¹ (shiftSet (symmDiff Ω ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) u₀) := by
      ext w
      simp only [V, V₀, dilateSet, shiftSet, mem_symmDiff, mem_ofPred_eq, mem_preimage, inv_inv]
      have hadd : u (Nat.floor r⁻¹) + h • w = u₀ + h • w + (u (Nat.floor r⁻¹) - u₀) := by abel
      rw [hadd]
      exact or_comm
    rw [hsymm, volume_dilateSet (inv_pos.mpr hh)]
    have hsh : volume (shiftSet (symmDiff Ω ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) u₀) =
        volume (symmDiff Ω ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) :=
      measure_preimage_add volume u₀ _
    rw [hsh]
    have hfin : volume (symmDiff Ω ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) ≠ ⊤ := by
      have h1 : volume (Ω \ ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) ≠ ⊤ :=
        ne_top_of_le_ne_top hΩ_vol.ne (measure_mono sdiff_subset)
      have h2 : volume (((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω) \ Ω) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [measure_preimage_add_right]; exact hΩ_vol.ne) (measure_mono sdiff_subset)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le _ _)
    have htr := volume_symmDiff_translate_le hΩ_meas hΩ_vol.ne hΩ_per.ne (u (Nat.floor r⁻¹) - u₀)
    have hle : volume (symmDiff Ω ((fun x => x + (u (Nat.floor r⁻¹) - u₀)) ⁻¹' Ω)) ≤
        ENNReal.ofReal (2 * ‖u (Nat.floor r⁻¹) - u₀‖ * perReal Ω) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal htr
    exact mul_le_mul_of_nonneg_left hle zero_le
  have hlim := ha_cont V V₀ hVm hV₀ hL1
  have hr_tend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun n => inv_pos.mpr (by positivity)⟩
  have hcomp : Tendsto (fun n : ℕ => a (V (((n + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 (a V₀)) :=
    hlim.comp hr_tend
  have hshift : (fun n : ℕ => a (V (((n + 1 : ℕ) : ℝ)⁻¹))) =
      fun n : ℕ => a (dilateSet h⁻¹ (shiftSet Ω (u (n + 1)))) := by
    ext n
    simp only [V, inv_inv, Nat.floor_natCast]
  rw [hshift] at hcomp
  exact (tendsto_add_atTop_iff_nat 1).mp hcomp

theorem measurable_localG_shift {d : ℕ} {a : Set (Euc d) → ℝ} {k : Euc d → ℝ}
    (ha_cont : IsLocallyL1Continuous a) (ha_maj : LocalMajorant k a)
    {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_vol : volume Ω < ⊤) (hΩ_per : HasFinitePerimeter Ω) {h : ℝ} (hh : 0 < h) :
    Measurable (fun u : Euc d => localG a k (dilateSet h⁻¹ (shiftSet Ω u))) := by
  have ha_c := continuous_shift_of_locallyL1Continuous ha_cont hΩ_meas hΩ_vol hΩ_per hh
  have hb_cont_L1 : IsLocallyL1Continuous (localB k) := fun V V₀ hVm hV₀ hconv =>
    localB_tendsto_of_localL1 ha_maj hVm hV₀ hconv
  have hb_c := continuous_shift_of_locallyL1Continuous hb_cont_L1 hΩ_meas hΩ_vol hΩ_per hh
  unfold localG
  exact measurable_const.max (measurable_const.min
    (Measurable.ite (measurableSet_lt measurable_const hb_c.measurable)
      (ha_c.measurable.div hb_c.measurable) measurable_const))

/-- Any locally-`L¹`-continuous observable varies continuously with the half-space depth `s`. -/
theorem continuous_halfSpace_of_locallyL1Continuous {d : ℕ} (hd : 0 < d) {a : Set (Euc d) → ℝ}
    (ha_cont : IsLocallyL1Continuous a) {n : Euc d} (hn : ‖n‖ = 1) :
    Continuous (fun s : ℝ => a {w : Euc d | inner ℝ n w < s}) := by
  let Hn : ℝ → Set (Euc d) := fun s => {w : Euc d | inner ℝ n w < s}
  have hHn_meas : ∀ s : ℝ, MeasurableSet (Hn s) := fun s =>
    (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  let V : ℝ → Set (Euc d) := fun r => Hn (u (Nat.floor r⁻¹))
  have hL1 : TendstoLocalL1 V (Hn u₀) := by
    intro R hR
    have hupper : Tendsto (fun r : ℝ => ENNReal.ofReal ((2 * R) ^ (d - 1) * |u (Nat.floor r⁻¹) - u₀|))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hfloor : Tendsto (fun r : ℝ => Nat.floor r⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
        rw [tendsto_atTop]
        intro N
        filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (N : ℝ))] with r hr
        exact Nat.le_floor hr
      have hu_comp : Tendsto (fun r : ℝ => |u (Nat.floor r⁻¹) - u₀|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp (hu.comp hfloor))
      have hreal : Tendsto (fun r : ℝ => (2 * R) ^ (d - 1) * |u (Nat.floor r⁻¹) - u₀|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hu_comp.const_mul ((2 * R) ^ (d - 1))
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rw [ENNReal.ofReal_zero] at h0
      exact h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun r => ?_)
    set s := u (Nat.floor r⁻¹)
    have hsub : symmDiff (Hn s) (Hn u₀) ∩ Metric.ball (0 : Euc d) R ⊆
        {w : Euc d | min s u₀ ≤ inner ℝ n w ∧ inner ℝ n w ≤ max s u₀} ∩ Metric.ball (0 : Euc d) R := by
      intro w ⟨hw, hB⟩
      refine ⟨?_, hB⟩
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Hn, mem_ofPred_eq, not_lt] at h1 h2
        exact ⟨(min_le_right s u₀).trans h2, h1.le.trans (le_max_left s u₀)⟩
      · simp only [Hn, mem_ofPred_eq, not_lt] at h1 h2
        exact ⟨(min_le_left s u₀).trans h2, h1.le.trans (le_max_right s u₀)⟩
    refine (measure_mono hsub).trans ?_
    have hle := volume_slab_inter_ball_le hd hn (min_le_max (a := s) (b := u₀)) hR
    have hdiff : max s u₀ - min s u₀ = |s - u₀| := by
      rcases le_total s u₀ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    rwa [hdiff] at hle
  have hlim := ha_cont V (Hn u₀) (fun r _ => hHn_meas _) (hHn_meas u₀) hL1
  have hr_tend : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun m => inv_pos.mpr (by positivity)⟩
  have hcomp : Tendsto (fun m : ℕ => a (V (((m + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 (a (Hn u₀))) :=
    hlim.comp hr_tend
  have hsh : (fun m : ℕ => a (V (((m + 1 : ℕ) : ℝ)⁻¹))) = fun m => a (Hn (u (m + 1))) := by
    ext m; simp only [V, inv_inv, Nat.floor_natCast]
  rw [hsh] at hcomp
  exact (tendsto_add_atTop_iff_nat 1).mp hcomp

/-! ## 4. Proof of Lemma 2.1 (`lemma_local`) -/

/-- **Lemma 2.1 (`local`)**: For every rotation-invariant, locally-`L¹`-continuous observable `a`
with majorant `k > 0` a.e. and `∫ (1 + |z|) k(z) dz < ∞`, and every measurable finite-volume
finite-perimeter set `Ω ⊂ ℝ^d` (`d ≥ 2`),
`lim_{h → 0⁺} h^{d-1} ∫_{h⁻¹ Ω} a(h⁻¹ Ω - x) dx = Per(Ω) ∫_0^∞ a(H_s) ds`. -/
theorem lemma_local {d : ℕ} (hd : 2 ≤ d)
    {a : Set (Euc d) → ℝ} {k : Euc d → ℝ}
    (ha_rot : IsRotationInvariant a)
    (ha_cont : IsLocallyL1Continuous a)
    (ha_maj : LocalMajorant k a)
    {Ω : Set (Euc d)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_vol : volume Ω < ⊤) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) :
    Tendsto
      (fun h : ℝ =>
        h ^ ((d : ℝ) - 1) *
          ∫ x in dilateSet h⁻¹ Ω, a (shiftSet (dilateSet h⁻¹ Ω) x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (perReal Ω * ∫ s in Set.Ioi (0 : ℝ), a (halfSpace (dim_pos_of_two_le hd) s))) := by
  have hd0 : 0 < d := dim_pos_of_two_le hd
  have hμ_fin : IsFiniteMeasure hBV.μ := hBV.μ_finite
  have hint_k := integrable_k_of_localMajorant ha_maj
  have hint_nk := integrable_norm_mul_k_of_localMajorant ha_maj
  -- Step 1: For every h > 0, rewrite LHS via dilation u = h • x and Fubini in (u, z)
  have hlhs_eq : ∀ h : ℝ, 0 < h →
      h ^ ((d : ℝ) - 1) * ∫ x in dilateSet h⁻¹ Ω, a (shiftSet (dilateSet h⁻¹ Ω) x) =
      ∫ z : Euc d, k z *
        (h⁻¹ * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u))) := by
    intro h hh
    have hshift_eq : ∀ x : Euc d,
        shiftSet (dilateSet h⁻¹ Ω) x = dilateSet h⁻¹ (shiftSet Ω (h • x)) := by
      intro x; ext w
      simp only [shiftSet, dilateSet, mem_ofPred_eq, inv_inv, smul_add]
    have hscale : h ^ ((d : ℝ) - 1) * ∫ x in dilateSet h⁻¹ Ω, a (shiftSet (dilateSet h⁻¹ Ω) x) =
        h⁻¹ * ∫ u in Ω, a (dilateSet h⁻¹ (shiftSet Ω u)) := by
      have h1 : (∫ x in dilateSet h⁻¹ Ω, a (shiftSet (dilateSet h⁻¹ Ω) x)) =
          ∫ x in dilateSet h⁻¹ Ω, a (dilateSet h⁻¹ (shiftSet Ω ((h⁻¹)⁻¹ • x))) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [inv_inv, hshift_eq]
      rw [h1, setIntegral_dilateSet (inv_pos.mpr hh) Ω (fun u => a (dilateSet h⁻¹ (shiftSet Ω u)))]
      rw [← mul_assoc]
      congr 1
      rw [Real.rpow_sub hh, Real.rpow_natCast, Real.rpow_one, inv_pow]
      field_simp [hh.ne']
    rw [hscale]
    have hg_meas := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
    have hexpand_u : ∀ u : Euc d,
        a (dilateSet h⁻¹ (shiftSet Ω u)) =
        ∫ z : Euc d, ((dilateSet h⁻¹ (shiftSet Ω u))ᶜ).indicator
          (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) z := by
      intro u
      have hWu : MeasurableSet (dilateSet h⁻¹ (shiftSet Ω u)) :=
        (hΩ_meas.preimage (measurable_const.add measurable_id)).preimage (measurable_const_smul (h⁻¹)⁻¹)
      rw [a_eq_localB_mul_localG ha_maj hWu, localB, ← integral_mul_const, integral_indicator hWu.compl]
    have hprod_int : Integrable
        (fun p : Euc d × Euc d =>
          ((dilateSet h⁻¹ (shiftSet Ω p.1))ᶜ).indicator
            (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω p.1))) p.2)
        ((volume.restrict Ω).prod volume) := by
      let S : Set (Euc d × Euc d) := {p | p.1 + h • p.2 ∉ Ω}
      have hset : MeasurableSet S :=
        (hΩ_meas.preimage (measurable_fst.add ((measurable_const_smul h).comp measurable_snd))).compl
      have hrew : (fun p : Euc d × Euc d =>
          ((dilateSet h⁻¹ (shiftSet Ω p.1))ᶜ).indicator
            (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω p.1))) p.2) =
          S.indicator (fun p => k p.2 * localG a k (dilateSet h⁻¹ (shiftSet Ω p.1))) := by
        ext ⟨u, z⟩
        have hiff : z ∈ (dilateSet h⁻¹ (shiftSet Ω u))ᶜ ↔ (u, z) ∈ S := by
          simp [S, dilateSet, shiftSet]
        by_cases hc : (u, z) ∈ S
        · rw [Set.indicator_of_mem (hiff.mpr hc), Set.indicator_of_mem hc]
        · rw [Set.indicator_of_notMem (mt hiff.mp hc), Set.indicator_of_notMem hc]
      rw [hrew]
      have hm : AEStronglyMeasurable
          (S.indicator (fun p => k p.2 * localG a k (dilateSet h⁻¹ (shiftSet Ω p.1))))
          ((volume.restrict Ω).prod volume) :=
        (((ha_maj.1.comp measurable_snd).mul (hg_meas.comp measurable_fst)).indicator hset).aestronglyMeasurable
      have hdom : Integrable (fun p : Euc d × Euc d => ‖k p.2‖) ((volume.restrict Ω).prod volume) := by
        have h1 : Integrable (fun _ : Euc d => (1 : ℝ)) (volume.restrict Ω) := integrableOn_const hΩ_vol.ne
        simpa using h1.mul_prod hint_k.norm
      refine hdom.mono' hm (Eventually.of_forall fun ⟨u, z⟩ => ?_)
      by_cases hc : (u, z) ∈ S
      · rw [Set.indicator_of_mem hc, norm_mul]
        simp only [Real.norm_eq_abs]
        have h1 := abs_localG_le_one_all a k (dilateSet h⁻¹ (shiftSet Ω u))
        nlinarith [abs_nonneg (k z)]
      · rw [Set.indicator_of_notMem hc, norm_zero]
        exact norm_nonneg _
    calc h⁻¹ * ∫ u in Ω, a (dilateSet h⁻¹ (shiftSet Ω u))
        = h⁻¹ * ∫ u in Ω, ∫ z : Euc d,
            ((dilateSet h⁻¹ (shiftSet Ω u))ᶜ).indicator
              (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) z := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hexpand_u)
      _ = h⁻¹ * ∫ z : Euc d, ∫ u in Ω,
            ((dilateSet h⁻¹ (shiftSet Ω u))ᶜ).indicator
              (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) z := by
          congr 1; exact integral_integral_swap hprod_int
      _ = ∫ z : Euc d, k z *
            (h⁻¹ * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u))) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          have hslice : (∫ u in Ω,
              ((dilateSet h⁻¹ (shiftSet Ω u))ᶜ).indicator
                (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) z) =
              k z * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u)) := by
            have hsetz : MeasurableSet (((fun y : Euc d => y + h • z) ⁻¹' Ω)ᶜ) :=
              (hΩ_meas.preimage (measurable_id.add_const (h • z))).compl
            have hrew_u : (fun u : Euc d => ((dilateSet h⁻¹ (shiftSet Ω u))ᶜ).indicator
                (fun z => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) z) =
                (((fun y : Euc d => y + h • z) ⁻¹' Ω)ᶜ).indicator
                  (fun u => k z * localG a k (dilateSet h⁻¹ (shiftSet Ω u))) := by
              ext u
              by_cases hu : u + h • z ∈ Ω
              · have h1 : z ∉ (dilateSet h⁻¹ (shiftSet Ω u))ᶜ := by simp [dilateSet, shiftSet, hu]
                have h2 : u ∉ ((fun y : Euc d => y + h • z) ⁻¹' Ω)ᶜ := by simp [hu]
                rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
              · have h1 : z ∈ (dilateSet h⁻¹ (shiftSet Ω u))ᶜ := by simp [dilateSet, shiftSet, hu]
                have h2 : u ∈ ((fun y : Euc d => y + h • z) ⁻¹' Ω)ᶜ := by simp [hu]
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            rw [hrew_u, setIntegral_indicator hsetz, integral_const_mul]
            have hinter : Ω ∩ ((fun y : Euc d => y + h • z) ⁻¹' Ω)ᶜ =
                Ω \ ((fun y : Euc d => y + h • z) ⁻¹' Ω) := rfl
            rw [hinter]
          dsimp only; rw [hslice]; ring
  -- Step 2: For every fixed z, pass to the limit h → 0⁺ in the inner integral
  let Hn : Euc d → ℝ → Set (Euc d) := fun n s => {w : Euc d | inner ℝ n w < s}
  let innerLim : Euc d → ℝ := fun z =>
    ∫ t in Set.Ioo (0 : ℝ) 1,
      ∫ y : Euc d,
        localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
          max (inner ℝ z (hBV.outerNormal y)) 0 ∂hBV.μ
  have hHn_meas : ∀ n : Euc d, ∀ s : ℝ, MeasurableSet (Hn n s) := fun n s =>
    (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hinner_lim : ∀ z : Euc d,
      Tendsto (fun h : ℝ =>
        h⁻¹ * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u)))
        (𝓝[>] (0 : ℝ)) (𝓝 (innerLim z)) := by
    intro z
    have hseg := (hBV.segment_approx z (localG a k) (abs_localG_le_one_all a k)
      (fun h hh => measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh)).2
    have hmaj_tend : Tendsto (fun h : ℝ =>
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ∫ y : Euc d,
            localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
              max (inner ℝ z (hBV.outerNormal y)) 0 ∂hBV.μ)
        (𝓝[>] (0 : ℝ)) (𝓝 (innerLim z)) := by
      have ht_tend : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          Tendsto (fun h : ℝ =>
            ∫ y : Euc d,
              localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
                max (inner ℝ z (hBV.outerNormal y)) 0 ∂hBV.μ)
            (𝓝[>] (0 : ℝ))
            (𝓝 (∫ y : Euc d,
              localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
                max (inner ℝ z (hBV.outerNormal y)) 0 ∂hBV.μ)) := by
        intro t _
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ : Euc d => ‖z‖) ?_ ?_ (integrable_const ‖z‖) ?_
        · filter_upwards [self_mem_nhdsWithin] with h hh
          have hgm := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
          exact ((hgm.comp (measurable_id.sub measurable_const)).mul
            ((continuous_inner.measurable.comp (measurable_const.prodMk hBV.outerNormal_measurable)).max
              measurable_const)).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with h _
          filter_upwards [hBV.outerNormal_unit] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := abs_localG_le_one_all a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z)))
          have h2 : |max (inner ℝ z (hBV.outerNormal y)) 0| ≤ ‖z‖ := by
            rw [abs_of_nonneg (le_max_right _ _)]
            refine max_le ?_ (norm_nonneg z)
            calc inner ℝ z (hBV.outerNormal y) ≤ |inner ℝ z (hBV.outerNormal y)| := le_abs_self _
              _ ≤ ‖z‖ * ‖hBV.outerNormal y‖ := abs_real_inner_le_norm _ _
              _ = ‖z‖ := by rw [hy, mul_one]
          nlinarith [abs_nonneg (max (inner ℝ z (hBV.outerNormal y)) 0)]
        · filter_upwards [hBV.outerNormal_unit, hBV.blowUp] with y hy hbu
          by_cases hzn : inner ℝ z (hBV.outerNormal y) ≤ 0
          · have hmax0 : max (inner ℝ z (hBV.outerNormal y)) 0 = 0 := max_eq_right hzn
            simp [hmax0]
          · push Not at hzn
            have hsh := tendsto_localL1_shift (t := t) (z := z) hbu
            have hset_eq : (fun w : Euc d => w - t • z) ⁻¹' {w : Euc d | inner ℝ (hBV.outerNormal y) w < 0} =
                Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y)) := by
              ext w
              simp only [mem_preimage, mem_ofPred_eq, Hn, inner_sub_right, inner_smul_right,
                real_inner_comm (hBV.outerNormal y) z, sub_lt_zero]
            rw [hset_eq] at hsh
            have hVm : ∀ h : ℝ, 0 < h → MeasurableSet (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) :=
              fun h _ => (hΩ_meas.preimage (measurable_const.add measurable_id)).preimage
                (measurable_const_smul (h⁻¹)⁻¹)
            have ha_t := ha_cont _ _ hVm (hHn_meas _ _) hsh
            have hb_t := localB_tendsto_of_localL1 ha_maj hVm (hHn_meas _ _) hsh
            have hb_pos := localB_pos_of_halfSpace ha_maj hy (t * inner ℝ z (hBV.outerNormal y))
            have hg_t : Tendsto (fun h : ℝ => localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))))
                (𝓝[>] (0 : ℝ))
                (𝓝 (localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))))) := by
              rw [localG_eq_div ha_maj (hHn_meas _ _) hb_pos]
              have hdiv := ha_t.div hb_t hb_pos.ne'
              refine hdiv.congr' ?_
              filter_upwards [self_mem_nhdsWithin, hb_t.eventually (lt_mem_nhds hb_pos)] with h hh hbh
              exact (localG_eq_div ha_maj (hVm h hh) hbh).symm
            exact hg_t.mul_const _
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => ‖z‖ * (hBV.μ Set.univ).toReal) ?_ ?_
        (integrableOn_const (by simp)) (ae_restrict_of_forall_mem measurableSet_Ioo ht_tend)
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hgm := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
        have hprod_m : Measurable (fun p : ℝ × Euc d =>
            localG a k (dilateSet h⁻¹ (shiftSet Ω (p.2 - (p.1 * h) • z))) *
              max (inner ℝ z (hBV.outerNormal p.2)) 0) :=
          (hgm.comp (measurable_snd.sub ((measurable_fst.mul measurable_const).smul measurable_const))).mul
            ((continuous_inner.measurable.comp (measurable_const.prodMk (hBV.outerNormal_measurable.comp measurable_snd))).max
              measurable_const)
        exact hprod_m.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        refine Eventually.of_forall fun t => ?_
        rw [Real.norm_eq_abs]
        have hgm := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
        have hmeas_y : AEStronglyMeasurable
            (fun y : Euc d => localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
              max (inner ℝ z (hBV.outerNormal y)) 0) hBV.μ :=
          ((hgm.comp (measurable_id.sub measurable_const)).mul
            ((continuous_inner.measurable.comp (measurable_const.prodMk hBV.outerNormal_measurable)).max
              measurable_const)).aestronglyMeasurable
        have hbd_y : ∀ᵐ y ∂hBV.μ,
            ‖localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
              max (inner ℝ z (hBV.outerNormal y)) 0‖ ≤ ‖z‖ := by
          filter_upwards [hBV.outerNormal_unit] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := abs_localG_le_one_all a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z)))
          have h2 : |max (inner ℝ z (hBV.outerNormal y)) 0| ≤ ‖z‖ := by
            rw [abs_of_nonneg (le_max_right _ _)]
            refine max_le ?_ (norm_nonneg z)
            calc inner ℝ z (hBV.outerNormal y) ≤ |inner ℝ z (hBV.outerNormal y)| := le_abs_self _
              _ ≤ ‖z‖ * ‖hBV.outerNormal y‖ := abs_real_inner_le_norm _ _
              _ = ‖z‖ := by rw [hy, mul_one]
          nlinarith [abs_nonneg (max (inner ℝ z (hBV.outerNormal y)) 0)]
        calc |∫ y : Euc d, localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
                max (inner ℝ z (hBV.outerNormal y)) 0 ∂hBV.μ|
            ≤ ∫ y : Euc d, ‖localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) *
                max (inner ℝ z (hBV.outerNormal y)) 0‖ ∂hBV.μ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Euc d, ‖z‖ ∂hBV.μ :=
              integral_mono_ae ((integrable_const ‖z‖).mono' hmeas_y hbd_y).norm (integrable_const ‖z‖) hbd_y
          _ = ‖z‖ * (hBV.μ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm]; rfl
    have hsum := hseg.add hmaj_tend
    rw [zero_add] at hsum
    exact hsum.congr fun h => by ring
  -- Step 3: Outer DCT in z with majorant `perReal Ω * (‖z‖ * k z)`
  have houter_tend : Tendsto
      (fun h : ℝ =>
        ∫ z : Euc d, k z *
          (h⁻¹ * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z : Euc d, k z * innerLim z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : Euc d => perReal Ω * (‖z‖ * k z)) ?_ ?_ (hint_nk.const_mul (perReal Ω)) ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hgm := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
      let S : Set (Euc d × Euc d) := {p | p.2 ∈ Ω ∧ p.2 + h • p.1 ∉ Ω}
      have hset : MeasurableSet S :=
        (hΩ_meas.preimage measurable_snd).inter
          (hΩ_meas.preimage (measurable_snd.add ((measurable_const_smul h).comp measurable_fst))).compl
      have hfn : Measurable (fun p : Euc d × Euc d =>
          S.indicator (fun q => localG a k (dilateSet h⁻¹ (shiftSet Ω q.2))) p) :=
        (hgm.comp measurable_snd).indicator hset
      have hslice_eq : ∀ z : Euc d,
          (∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u))) =
          ∫ u : Euc d, S.indicator (fun q => localG a k (dilateSet h⁻¹ (shiftSet Ω q.2))) (z, u) := by
        intro z
        have hmz : MeasurableSet (Ω \ ((fun y : Euc d => y + h • z) ⁻¹' Ω)) :=
          hΩ_meas.diff (hΩ_meas.preimage (by fun_prop))
        rw [← integral_indicator hmz]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hiff : u ∈ Ω \ ((fun y : Euc d => y + h • z) ⁻¹' Ω) ↔ (z, u) ∈ S := by
          simp [S, Set.mem_sdiff]
        by_cases hu : (z, u) ∈ S
        · dsimp only; rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu]
        · dsimp only; rw [Set.indicator_of_notMem (mt hiff.mp hu), Set.indicator_of_notMem hu]
      simp_rw [hslice_eq]
      exact (ha_maj.1.mul (measurable_const.mul hfn.stronglyMeasurable.integral_prod_right.measurable)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [ha_maj.2.1] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz]
      have hbd := (hBV.segment_approx z (localG a k) (abs_localG_le_one_all a k)
        (fun h' hh' => measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh')).1 h hh
      calc k z * |h⁻¹ * ∫ u in Ω \ ((fun y => y + h • z) ⁻¹' Ω), localG a k (dilateSet h⁻¹ (shiftSet Ω u))|
          ≤ k z * (‖z‖ * perReal Ω) := mul_le_mul_of_nonneg_left hbd hz.le
        _ = perReal Ω * (‖z‖ * k z) := by ring
    · exact Eventually.of_forall fun z => (hinner_lim z).const_mul (k z)
  -- Step 4: Evaluate `∫ z, k z * innerLim z = perReal Ω * ∫ s > 0, a (halfSpace hd0 s)`
  have heval : (∫ z : Euc d, k z * innerLim z) =
      perReal Ω * ∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s) := by
    have hinner_eq : ∀ y : Euc d, ‖hBV.outerNormal y‖ = 1 →
        (∫ z : Euc d, k z *
          (∫ t in Set.Ioo (0 : ℝ) 1,
            localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
              max (inner ℝ z (hBV.outerNormal y)) 0)) =
        ∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s) := by
      intro y hy
      set n := hBV.outerNormal y
      have hinner_t : ∀ z : Euc d,
          (∫ t in Set.Ioo (0 : ℝ) 1, localG a k (Hn n (t * inner ℝ z n)) * max (inner ℝ z n) 0) =
          ∫ s in Set.Ioi (0 : ℝ),
            if s < inner ℝ z n then localG a k (Hn n s) else 0 := by
        intro z
        by_cases hzn : inner ℝ z n ≤ 0
        · have hmax0 : max (inner ℝ z n) 0 = 0 := max_eq_right hzn
          simp only [hmax0, mul_zero, integral_zero]
          symm
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hnot : ¬ s < inner ℝ z n := by linarith [show 0 < s from hs]
          simp [hnot]
        · push Not at hzn
          rw [max_eq_left hzn.le]
          set c := inner ℝ z n
          have hc : 0 < c := hzn
          rw [integral_mul_const]
          have hchg : (∫ t in Set.Ioo (0 : ℝ) 1, localG a k (Hn n (t * c))) * c =
              ∫ s in Set.Ioo (0 : ℝ) c, localG a k (Hn n s) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one,
              ← intervalIntegral.integral_of_le hc.le,
              intervalIntegral.integral_comp_mul_right (fun s => localG a k (Hn n s)) hc.ne']
            simp only [zero_mul, one_mul, smul_eq_mul]
            field_simp [hc.ne']
          rw [hchg]
          have hind : (∫ s in Set.Ioi (0 : ℝ), if s < c then localG a k (Hn n s) else 0) =
              ∫ s in Set.Ioo (0 : ℝ) c, localG a k (Hn n s) := by
            have heq : (fun s : ℝ => if s < c then localG a k (Hn n s) else 0) =
                (Set.Iio c).indicator (fun s => localG a k (Hn n s)) := by
              ext s; by_cases hs : s < c <;> simp [hs]
            rw [heq, setIntegral_indicator measurableSet_Iio]
            have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio c = Set.Ioo 0 c := rfl
            rw [hinter]
          rw [hind]
      simp_rw [hinner_t]
      have hmeas_g : Measurable (fun s : ℝ => localG a k (Hn n s)) := by
        have ha_s := continuous_halfSpace_of_locallyL1Continuous hd0 ha_cont hy
        have hb_cont_L1 : IsLocallyL1Continuous (localB k) := fun V V₀ hVm hV₀ hconv =>
          localB_tendsto_of_localL1 ha_maj hVm hV₀ hconv
        have hb_s := continuous_halfSpace_of_locallyL1Continuous hd0 hb_cont_L1 hy
        unfold localG
        exact measurable_const.max (measurable_const.min
          (Measurable.ite (measurableSet_lt measurable_const hb_s.measurable)
            (ha_s.measurable.div hb_s.measurable) measurable_const))
      let Q : Set (Euc d × ℝ) := {p | p.2 < inner ℝ p.1 n}
      have hprod_zs : Integrable
          (fun p : Euc d × ℝ =>
            k p.1 * (if p.2 < inner ℝ p.1 n then localG a k (Hn n p.2) else 0))
          (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have hset : MeasurableSet Q :=
          measurableSet_lt measurable_snd
            (continuous_inner.measurable.comp (measurable_fst.prodMk measurable_const))
        have hrew : (fun p : Euc d × ℝ =>
            k p.1 * (if p.2 < inner ℝ p.1 n then localG a k (Hn n p.2) else 0)) =
            Q.indicator (fun p => k p.1 * localG a k (Hn n p.2)) := by
          ext ⟨z, s⟩
          by_cases h : (z, s) ∈ Q
          · have hlt : s < inner ℝ z n := h
            simp only [hlt, ite_true, Set.indicator_of_mem h]
          · have hnot : ¬ s < inner ℝ z n := h
            simp only [hnot, ite_false, mul_zero, Set.indicator_of_notMem h]
        rw [hrew]
        have hm : AEStronglyMeasurable
            (Q.indicator (fun p => k p.1 * localG a k (Hn n p.2)))
            (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
          (((ha_maj.1.comp measurable_fst).mul (hmeas_g.comp measurable_snd)).indicator hset).aestronglyMeasurable
        rw [integrable_prod_iff hm]
        refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
        · have hbd : Integrable (fun s : ℝ => (Set.Iio (inner ℝ z n)).indicator (fun _ => ‖k z‖) s)
              (volume.restrict (Set.Ioi (0 : ℝ))) := by
            rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
              Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
            have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iio (inner ℝ z n) = Set.Ioo 0 (inner ℝ z n) := rfl
            rw [h1]
            exact integrableOn_const (by simp)
          have hmz_s : AEStronglyMeasurable
              (fun s : ℝ => Q.indicator (fun p => k p.1 * localG a k (Hn n p.2)) (z, s))
              (volume.restrict (Set.Ioi (0 : ℝ))) := by
            have heq : (fun s : ℝ => Q.indicator (fun p => k p.1 * localG a k (Hn n p.2)) (z, s)) =
                (Set.Iio (inner ℝ z n)).indicator (fun s => k z * localG a k (Hn n s)) := by
              ext s; by_cases hs : s < inner ℝ z n
              · rw [Set.indicator_of_mem (show (z, s) ∈ Q from hs),
                  Set.indicator_of_mem (show s ∈ Set.Iio (inner ℝ z n) from hs)]
              · rw [Set.indicator_of_notMem (show (z, s) ∉ Q from hs),
                  Set.indicator_of_notMem (show s ∉ Set.Iio (inner ℝ z n) from hs)]
            rw [heq]
            exact ((measurable_const.mul hmeas_g).indicator measurableSet_Iio).aestronglyMeasurable
          refine hbd.mono' hmz_s (Eventually.of_forall fun s => ?_)
          by_cases hs : s < inner ℝ z n
          · have hQ : (z, s) ∈ Q := hs
            have hI : s ∈ Set.Iio (inner ℝ z n) := hs
            rw [Set.indicator_of_mem hQ, Set.indicator_of_mem hI, norm_mul]
            simp only [Real.norm_eq_abs]
            have h1 := abs_localG_le_one_all a k (Hn n s)
            nlinarith [abs_nonneg (k z)]
          · have hQ : (z, s) ∉ Q := hs
            have hI : s ∉ Set.Iio (inner ℝ z n) := hs
            rw [Set.indicator_of_notMem hQ, Set.indicator_of_notMem hI, norm_zero]
        · refine hint_nk.mono' hm.norm.integral_prod_right' ?_
          filter_upwards [ha_maj.2.1] with z hz
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          calc ∫ s in Set.Ioi (0 : ℝ), ‖Q.indicator (fun p => k p.1 * localG a k (Hn n p.2)) (z, s)‖
              ≤ ∫ s in Set.Ioi (0 : ℝ), (Set.Iio (inner ℝ z n)).indicator (fun _ => k z) s := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_ (Eventually.of_forall fun s => ?_)
                · rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
                    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
                  have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iio (inner ℝ z n) = Set.Ioo 0 (inner ℝ z n) := rfl
                  rw [h1]
                  exact integrableOn_const (by simp)
                · dsimp only
                  by_cases hs : s < inner ℝ z n
                  · have hQ : (z, s) ∈ Q := hs
                    have hI : s ∈ Set.Iio (inner ℝ z n) := hs
                    rw [Set.indicator_of_mem hQ, Set.indicator_of_mem hI, norm_mul, Real.norm_eq_abs,
                      Real.norm_eq_abs, abs_of_pos hz]
                    have h1 := abs_localG_le_one_all a k (Hn n s)
                    nlinarith
                  · have hQ : (z, s) ∉ Q := hs
                    have hI : s ∉ Set.Iio (inner ℝ z n) := hs
                    rw [Set.indicator_of_notMem hQ, Set.indicator_of_notMem hI, norm_zero]
            _ = (volume (Set.Ioo (0 : ℝ) (inner ℝ z n))).toReal * k z := by
                rw [setIntegral_indicator measurableSet_Iio]
                have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio (inner ℝ z n) = Set.Ioo 0 (inner ℝ z n) := rfl
                rw [hinter, setIntegral_const, smul_eq_mul]; rfl
            _ ≤ ‖z‖ * k z := by
                gcongr
                rw [Real.volume_Ioo, sub_zero]
                by_cases hzn : 0 ≤ inner ℝ z n
                · rw [ENNReal.toReal_ofReal hzn]
                  calc inner ℝ z n ≤ |inner ℝ z n| := le_abs_self _
                    _ ≤ ‖z‖ * ‖n‖ := abs_real_inner_le_norm _ _
                    _ = ‖z‖ := by rw [hy, mul_one]
                · rw [ENNReal.ofReal_of_nonpos (not_le.mp hzn).le, ENNReal.toReal_zero]
                  exact norm_nonneg z
      calc ∫ z : Euc d, k z * (∫ s in Set.Ioi (0 : ℝ), if s < inner ℝ z n then localG a k (Hn n s) else 0)
          = ∫ z : Euc d, ∫ s in Set.Ioi (0 : ℝ),
              k z * (if s < inner ℝ z n then localG a k (Hn n s) else 0) := by
            refine integral_congr_ae (Eventually.of_forall fun z => (integral_const_mul _ _).symm)
        _ = ∫ s in Set.Ioi (0 : ℝ), ∫ z : Euc d,
              k z * (if s < inner ℝ z n then localG a k (Hn n s) else 0) :=
            integral_integral_swap hprod_zs
        _ = ∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
            have hslice : (∫ z : Euc d, k z * (if s < inner ℝ z n then localG a k (Hn n s) else 0)) =
                localB k (Hn n s) * localG a k (Hn n s) := by
              have hrew : (fun z : Euc d => k z * (if s < inner ℝ z n then localG a k (Hn n s) else 0)) =
                  fun z => ({w : Euc d | s < inner ℝ w n}).indicator k z * localG a k (Hn n s) := by
                ext z; by_cases h : s < inner ℝ z n
                · simp only [h, ite_true, Set.indicator_of_mem (show z ∈ {w : Euc d | s < inner ℝ w n} from h)]
                · simp only [h, ite_false, mul_zero, Set.indicator_of_notMem (show z ∉ {w : Euc d | s < inner ℝ w n} from h), zero_mul]
              have hms : MeasurableSet {w : Euc d | s < inner ℝ w n} :=
                (isOpen_lt continuous_const (by fun_prop)).measurableSet
              rw [hrew, integral_mul_const, integral_indicator hms]
              congr 1
              unfold localB
              refine setIntegral_congr_set ?_
              rw [ae_eq_set]
              have hd1 : {w : Euc d | s < inner ℝ w n} \ (Hn n s)ᶜ = ∅ := by
                ext w; simp only [Hn, Set.mem_sdiff, mem_ofPred_eq, mem_compl_iff, not_lt, mem_empty_iff_false, iff_false, not_and]
                intro h1 h2; rw [real_inner_comm] at h1; exact h2 h1.le
              have hd2 : (Hn n s)ᶜ \ {w : Euc d | s < inner ℝ w n} = {w : Euc d | inner ℝ n w = s} := by
                ext w; simp only [Hn, Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt]
                rw [real_inner_comm w n]
                exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
              have hn1 : ‖n‖ = 1 := hy
              rw [hd1, hd2, measure_empty, volume_hyperplane_eq_zero hd0 hn1 s]
              exact ⟨rfl, rfl⟩
            rw [hslice, ← a_eq_localB_mul_localG ha_maj (hHn_meas n s),
              a_halfSpace_eq_of_unit hd0 ha_rot hy s]
    -- Now swap z with (t, y) in `∫ z, k z * innerLim z` via product integrability on ℝ^d × (0,1) × ℝ^d
    let F : Euc d → ℝ → Euc d → ℝ := fun z t y =>
      k z * (localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
        max (inner ℝ z (hBV.outerNormal y)) 0)
    have hprod_zty : Integrable
        (fun p : Euc d × (ℝ × Euc d) => F p.1 p.2.1 p.2.2)
        (volume.prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ)) := by
      have hdom : Integrable (fun p : Euc d × (ℝ × Euc d) => ‖p.1‖ * k p.1)
          (volume.prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ)) := by
        have h1 : Integrable (fun _ : ℝ × Euc d => (1 : ℝ)) ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ) :=
          integrable_const 1
        simpa using hint_nk.mul_prod h1
      have hm_lim : AEStronglyMeasurable
          (fun p : Euc d × (ℝ × Euc d) => F p.1 p.2.1 p.2.2)
          (volume.prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ)) := by
        let Fseq : ℕ → Euc d × (ℝ × Euc d) → ℝ := fun m p =>
          let h : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
          k p.1 * (localG a k (dilateSet h⁻¹ (shiftSet Ω (p.2.2 - (p.2.1 * h) • p.1))) *
            max (inner ℝ p.1 (hBV.outerNormal p.2.2)) 0)
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := Fseq) ?_ ?_
        · intro m
          have hh : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
          have hgm := measurable_localG_shift ha_cont ha_maj hΩ_meas hΩ_vol hΩ_per hh
          exact ((ha_maj.1.comp measurable_fst).mul
            ((hgm.comp ((measurable_snd.comp measurable_snd).sub
              (((measurable_fst.comp measurable_snd).mul measurable_const).smul measurable_fst))).mul
              ((continuous_inner.measurable.comp
                (measurable_fst.prodMk (hBV.outerNormal_measurable.comp (measurable_snd.comp measurable_snd)))).max
                measurable_const))).aestronglyMeasurable
        · have hae_y : ∀ᵐ p : Euc d × (ℝ × Euc d) ∂(volume.prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ)),
              ‖hBV.outerNormal p.2.2‖ = 1 ∧
              TendstoLocalL1 (fun h => dilateSet h⁻¹ (shiftSet Ω p.2.2))
                {w : Euc d | inner ℝ (hBV.outerNormal p.2.2) w < 0} :=
            Measure.quasiMeasurePreserving_snd.ae
              (Measure.quasiMeasurePreserving_snd.ae (hBV.outerNormal_unit.and hBV.blowUp))
          filter_upwards [hae_y] with ⟨z, t, y⟩ ⟨hy, hbu⟩
          by_cases hzn : inner ℝ z (hBV.outerNormal y) ≤ 0
          · have hmax0 : max (inner ℝ z (hBV.outerNormal y)) 0 = 0 := max_eq_right hzn
            simp [Fseq, F, hmax0]
          · push Not at hzn
            have hsh := tendsto_localL1_shift (t := t) (z := z) hbu
            have hset_eq : (fun w : Euc d => w - t • z) ⁻¹' {w : Euc d | inner ℝ (hBV.outerNormal y) w < 0} =
                Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y)) := by
              ext w
              simp only [mem_preimage, mem_ofPred_eq, Hn, inner_sub_right, inner_smul_right,
                real_inner_comm (hBV.outerNormal y) z, sub_lt_zero]
            rw [hset_eq] at hsh
            have hVm : ∀ h : ℝ, 0 < h → MeasurableSet (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))) :=
              fun h _ => (hΩ_meas.preimage (measurable_const.add measurable_id)).preimage
                (measurable_const_smul (h⁻¹)⁻¹)
            have ha_t := ha_cont _ _ hVm (hHn_meas _ _) hsh
            have hb_t := localB_tendsto_of_localL1 ha_maj hVm (hHn_meas _ _) hsh
            have hb_pos := localB_pos_of_halfSpace ha_maj hy (t * inner ℝ z (hBV.outerNormal y))
            have hg_t : Tendsto (fun h : ℝ => localG a k (dilateSet h⁻¹ (shiftSet Ω (y - (t * h) • z))))
                (𝓝[>] (0 : ℝ))
                (𝓝 (localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))))) := by
              rw [localG_eq_div ha_maj (hHn_meas _ _) hb_pos]
              have hdiv := ha_t.div hb_t hb_pos.ne'
              refine hdiv.congr' ?_
              filter_upwards [self_mem_nhdsWithin, hb_t.eventually (lt_mem_nhds hb_pos)] with h hh hbh
              exact (localG_eq_div ha_maj (hVm h hh) hbh).symm
            have hr_tend : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
              rw [tendsto_nhdsWithin_iff]
              exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
                Eventually.of_forall fun m => inv_pos.mpr (by positivity)⟩
            exact ((hg_t.comp hr_tend).mul_const _).const_mul (k z)
      refine hdom.mono' hm_lim ?_
      have hae_both : ∀ᵐ p : Euc d × (ℝ × Euc d) ∂(volume.prod ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod hBV.μ)),
          0 < k p.1 ∧ ‖hBV.outerNormal p.2.2‖ = 1 :=
        (Measure.quasiMeasurePreserving_fst.ae ha_maj.2.1).and
          (Measure.quasiMeasurePreserving_snd.ae
            (Measure.quasiMeasurePreserving_snd.ae hBV.outerNormal_unit))
      filter_upwards [hae_both] with ⟨z, t, y⟩ ⟨hz, hy⟩
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hz]
      have h1 := abs_localG_le_one_all a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y)))
      have h2 : |max (inner ℝ z (hBV.outerNormal y)) 0| ≤ ‖z‖ := by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (norm_nonneg z)
        calc inner ℝ z (hBV.outerNormal y) ≤ |inner ℝ z (hBV.outerNormal y)| := le_abs_self _
          _ ≤ ‖z‖ * ‖hBV.outerNormal y‖ := abs_real_inner_le_norm _ _
          _ = ‖z‖ := by rw [hy, mul_one]
      have h12 : |localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y)))| *
          |max (inner ℝ z (hBV.outerNormal y)) 0| ≤ ‖z‖ := by
        nlinarith [abs_nonneg (max (inner ℝ z (hBV.outerNormal y)) 0)]
      nlinarith
    -- Clean Fubini swap: (z, (t, y)) ≃ (y, (z, t)) via prodAssoc ∘ swap
    let μz : Measure (Euc d) := volume
    let μt : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μy : Measure (Euc d) := hBV.μ
    let e : (Euc d × (Euc d × ℝ)) ≃ᵐ (Euc d × (ℝ × Euc d)) :=
      (MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc
    have hmp : MeasurePreserving e (μy.prod (μz.prod μt)) (μz.prod (μt.prod μy)) :=
      (MeasureTheory.measurePreserving_prodAssoc μz μt μy).comp Measure.measurePreserving_swap
    have hprod_yzt : Integrable
        (fun q : Euc d × (Euc d × ℝ) => F q.2.1 q.2.2 q.1)
        (μy.prod (μz.prod μt)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding (g := fun p : Euc d × (ℝ × Euc d) => F p.1 p.2.1 p.2.2)).mpr
        hprod_zty
    have hswap1 : (∫ z : Euc d, k z * innerLim z) =
        ∫ p : Euc d × (ℝ × Euc d), F p.1 p.2.1 p.2.2 ∂(μz.prod (μt.prod μy)) := by
      rw [integral_prod _ hprod_zty]
      refine integral_congr_ae ?_
      filter_upwards [(integrable_prod_iff hprod_zty.1).mp hprod_zty |>.1] with z hz_int
      rw [integral_prod _ hz_int]
      simp only [innerLim, F, integral_const_mul]
    have hswap2 : (∫ p : Euc d × (ℝ × Euc d), F p.1 p.2.1 p.2.2 ∂(μz.prod (μt.prod μy))) =
        ∫ y : Euc d,
          (∫ z : Euc d, k z *
            (∫ t in Set.Ioo (0 : ℝ) 1,
              localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
                max (inner ℝ z (hBV.outerNormal y)) 0)) ∂hBV.μ := by
      rw [← hmp.integral_comp e.measurableEmbedding (fun p : Euc d × (ℝ × Euc d) => F p.1 p.2.1 p.2.2)]
      change (∫ q : Euc d × (Euc d × ℝ), F q.2.1 q.2.2 q.1 ∂(μy.prod (μz.prod μt))) = _
      rw [integral_prod _ hprod_yzt]
      refine integral_congr_ae ?_
      filter_upwards [(integrable_prod_iff hprod_yzt.1).mp hprod_yzt |>.1] with y hy_int
      rw [integral_prod _ hy_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [F, integral_const_mul]
      rfl
    calc ∫ z : Euc d, k z * innerLim z
        = ∫ y : Euc d,
            (∫ z : Euc d, k z *
              (∫ t in Set.Ioo (0 : ℝ) 1,
                localG a k (Hn (hBV.outerNormal y) (t * inner ℝ z (hBV.outerNormal y))) *
                  max (inner ℝ z (hBV.outerNormal y)) 0)) ∂hBV.μ := hswap1.trans hswap2
      _ = ∫ _ : Euc d, (∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s)) ∂hBV.μ := by
          refine integral_congr_ae ?_
          filter_upwards [hBV.outerNormal_unit] with y hy
          exact hinner_eq y hy
      _ = (hBV.μ Set.univ).toReal * ∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s) := by
          rw [integral_const, smul_eq_mul]; rfl
      _ = perReal Ω * ∫ s in Set.Ioi (0 : ℝ), a (halfSpace hd0 s) := by
          rw [hBV.μ_total]
  rw [← heval]
  exact houter_tend.congr' (by filter_upwards [self_mem_nhdsWithin] with h hh; exact (hlhs_eq h hh).symm)

/-- Absolute integrability of `s ↦ a (halfSpace hd0 s)` on `(0, ∞)` under `LocalMajorant k a`
and `IsLocallyL1Continuous a`. -/
theorem integrableOn_halfSpace_of_localMajorant {d : ℕ} (hd : 0 < d)
    {a : Set (Euc d) → ℝ} {k : Euc d → ℝ}
    (ha_cont : IsLocallyL1Continuous a) (ha_maj : LocalMajorant k a) :
    IntegrableOn (fun s : ℝ => a (halfSpace hd s)) (Set.Ioi (0 : ℝ)) := by
  let i₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let e : Euc d := -EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp only [e, norm_neg, PiLp.norm_single, norm_one]
  have hHn_eq : ∀ s : ℝ, halfSpace hd s = {w : Euc d | inner ℝ e w < s} := by
    intro s; ext w
    simp only [halfSpace, mem_ofPred_eq, e, inner_neg_left, EuclideanSpace.inner_single_left,
      map_one, one_mul, neg_lt]
    rfl
  have ha_cont_s : Continuous (fun s : ℝ => a (halfSpace hd s)) := by
    have h1 := continuous_halfSpace_of_locallyL1Continuous hd ha_cont he
    simpa only [← hHn_eq] using h1
  have hint_nk := integrable_norm_mul_k_of_localMajorant ha_maj
  let Q : Set (Euc d × ℝ) := {p | p.2 < -p.1 i₀}
  have hQ_meas : MeasurableSet Q :=
    measurableSet_lt measurable_snd (by fun_prop)
  have hprod : Integrable (Q.indicator (fun p : Euc d × ℝ => k p.1))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hm : AEStronglyMeasurable (Q.indicator (fun p : Euc d × ℝ => k p.1))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      ((ha_maj.1.comp measurable_fst).indicator hQ_meas).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · have heq : (fun s : ℝ => Q.indicator (fun p : Euc d × ℝ => k p.1) (z, s)) =
          (Set.Iio (-z i₀)).indicator (fun _ => k z) := by
        ext s; by_cases hs : s < -z i₀
        · rw [Set.indicator_of_mem (show (z, s) ∈ Q from hs),
            Set.indicator_of_mem (show s ∈ Set.Iio (-z i₀) from hs)]
        · rw [Set.indicator_of_notMem (show (z, s) ∉ Q from hs),
            Set.indicator_of_notMem (show s ∉ Set.Iio (-z i₀) from hs)]
      rw [heq, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
      have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iio (-z i₀) = Set.Ioo 0 (-z i₀) := rfl
      rw [h1]
      exact integrableOn_const (by simp)
    · refine hint_nk.mono' hm.norm.integral_prod_right' ?_
      filter_upwards [ha_maj.2.1] with z hz
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : (fun s : ℝ => ‖Q.indicator (fun p : Euc d × ℝ => k p.1) (z, s)‖) =
          (Set.Iio (-z i₀)).indicator (fun _ => k z) := by
        ext s; by_cases hs : s < -z i₀
        · rw [Set.indicator_of_mem (show (z, s) ∈ Q from hs),
            Set.indicator_of_mem (show s ∈ Set.Iio (-z i₀) from hs),
            Real.norm_of_nonneg hz.le]
        · rw [Set.indicator_of_notMem (show (z, s) ∉ Q from hs),
            Set.indicator_of_notMem (show s ∉ Set.Iio (-z i₀) from hs), norm_zero]
      rw [heq, setIntegral_indicator measurableSet_Iio]
      have h1 : Set.Ioi (0 : ℝ) ∩ Set.Iio (-z i₀) = Set.Ioo 0 (-z i₀) := rfl
      rw [h1, setIntegral_const, smul_eq_mul]
      change (volume (Set.Ioo (0 : ℝ) (-z i₀))).toReal * k z ≤ ‖z‖ * k z
      rw [Real.volume_Ioo, sub_zero]
      gcongr
      by_cases hneg : 0 ≤ -z i₀
      · rw [ENNReal.toReal_ofReal hneg]
        have hle : |z i₀| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i₀
        linarith [neg_le_abs (z i₀)]
      · rw [ENNReal.ofReal_of_nonpos (not_le.mp hneg).le, ENNReal.toReal_zero]
        exact norm_nonneg z
  have hdom : IntegrableOn (fun s : ℝ => ∫ z : Euc d, Q.indicator (fun p : Euc d × ℝ => k p.1) (z, s))
      (Set.Ioi (0 : ℝ)) := hprod.integral_prod_right
  refine hdom.mono' ha_cont_s.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_eq_abs]
  have hmeas_H : MeasurableSet (halfSpace hd s) :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
  calc |a (halfSpace hd s)| ≤ ∫ z in (halfSpace hd s)ᶜ, k z := ha_maj.2.2.2 _ hmeas_H
    _ = ∫ z : Euc d, Q.indicator (fun p : Euc d × ℝ => k p.1) (z, s) := by
        have hms : MeasurableSet {z : Euc d | s < -z i₀} :=
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀).neg).measurableSet
        have hind : (fun z : Euc d => Q.indicator (fun p : Euc d × ℝ => k p.1) (z, s)) =
            ({z : Euc d | s < -z i₀}).indicator k := by
          ext z; by_cases hz : s < -z i₀
          · rw [Set.indicator_of_mem (show (z, s) ∈ Q from hz),
              Set.indicator_of_mem (show z ∈ {w : Euc d | s < -w i₀} from hz)]
          · rw [Set.indicator_of_notMem (show (z, s) ∉ Q from hz),
              Set.indicator_of_notMem (show z ∉ {w : Euc d | s < -w i₀} from hz)]
        rw [hind, integral_indicator hms]
        refine setIntegral_congr_set ?_
        rw [ae_eq_set]
        have hd1 : (halfSpace hd s)ᶜ \ {z : Euc d | s < -z i₀} = {w : Euc d | inner ℝ e w = s} := by
          ext w
          simp only [halfSpace, Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt, e,
            inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]
          change (w i₀ ≤ -s ∧ -w i₀ ≤ s) ↔ -w i₀ = s
          constructor
          · intro ⟨h1, h2⟩; linarith
          · intro h; exact ⟨by linarith, by linarith⟩
        have hd2 : {z : Euc d | s < -z i₀} \ (halfSpace hd s)ᶜ = ∅ := by
          ext w
          simp only [halfSpace, Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt,
            mem_empty_iff_false, iff_false]
          change ¬(s < -w i₀ ∧ ¬w i₀ ≤ -s)
          intro ⟨h1, h2⟩; exact h2 (by linarith)
        rw [hd1, hd2, measure_empty, volume_hyperplane_eq_zero hd he s]
        exact ⟨rfl, rfl⟩

end NeumannPerim
