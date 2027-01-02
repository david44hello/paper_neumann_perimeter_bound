-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NeumannPerim.Defs.Basic

/-!
# Comparator Challenge File

Declares the five main theorem/lemma/proposition/corollary statements compared by
`comparator` against `RegistrySolution`:
- `NeumannPerim.Paper.lemma_local` (Lemma 2.1)
- `NeumannPerim.Paper.lemma_comparison` (Lemma 3.1)
- `NeumannPerim.Paper.proposition_tests` (Proposition 5.1)
- `NeumannPerim.Paper.theorem_main_finite_perimeter` (Theorem 1.1, finite perimeter)
- `NeumannPerim.Paper.corollary_conj` (Corollary 1.2, finite or infinite perimeter, `σ ≥ 1`)
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace NeumannPerim.Paper

/-- **Lemma 2.1 (`local`)**: Local integration formula at the reduced boundary.
Assumes `d ≥ 2`, a rotation-invariant locally-`L¹`-continuous observable `a` dominated by
`b(V) = ∫_{Vᶜ} k(z) dz` with `k > 0` a.e. and `∫ (1 + |z|) k(z) dz < ∞`, a measurable set
`Ω ⊂ ℝ^d` of finite volume and finite perimeter, and De Giorgi blow-up + Galerne segment
domination data `DeGiorgiBlowUpData Ω`. -/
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
  sorry

/-- **Lemma 3.1 (`comparison`)**: Resolvent comparison `0 ≤ A ≤ T ≤ (1 + H_V)⁻¹` on `L²(V)`
for every open set `V ⊂ ℝ^d` and every self-adjoint contraction `F` on `VecL2 d` (in particular
the heat flow `F = e^{ε Δ}`). Uses only Lean's three standard axioms (no external inputs). -/
theorem lemma_comparison {d : ℕ} {V : Set (Euc d)} (hV : IsOpen V)
    {F : VecL2 d →L[ℂ] VecL2 d} (hF : IsSelfAdjointContraction F) :
    OpLe 0 (A_on hV.measurableSet) ∧
    OpLe (A_on hV.measurableSet) (T_on hV.measurableSet F) ∧
    OpLe (T_on hV.measurableSet F) (neumannResolvent V) := by
  sorry

/-- **Proposition 5.1 (`tests`)**: Sharp boundary lower bound for smooth nonincreasing compactly
supported spectral test functions `q : [0, ∞) → ℝ`. Assumes `d ≥ 2`, `Ω ⊂ ℝ^d` open with
`0 < |Ω| < ∞` and finite De Giorgi perimeter, `DeGiorgiBlowUpData Ω`, and the standard
Fourier/trace-class/Jensen background `ResolventSpectralBackground hd hΩ`. Does not use Nie (2026). -/
theorem proposition_tests {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    {q : ℝ → ℝ} (hq : IsSmoothTestQ q) :
    (((perReal Ω / 4) * ((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        ∫ p : Euc (d - 1), q (‖p‖ ^ 2)) : ℝ) : EReal) ≤
      Filter.liminf (fun h : ℝ => normalizedTestExcess Ω q h) (𝓝[>] (0 : ℝ)) := by
  sorry

/-- **Theorem 1.1 (`main`), finite-perimeter case**: Sharp Neumann perimeter lower bound for
Riesz means of every order `σ > 0` on any open set `Ω ⊂ ℝ^d` (`d ≥ 2`) with `0 < |Ω| < ∞`
and finite De Giorgi perimeter `P = Per(Ω)`. Assumes `DeGiorgiBlowUpData Ω`,
`ResolventSpectralBackground hd hΩ`, and Nie's counting bound `NieCountingBound d`. -/
theorem theorem_main_finite_perimeter {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω) (hΩ_per : HasFinitePerimeter Ω)
    (hBV : DeGiorgiBlowUpData Ω) (hBG : ResolventSpectralBackground hd hΩ)
    (hNie : NieCountingBound d)
    {σ : ℝ} (hσ : 0 < σ) :
    (((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) * perReal Ω : ℝ) : EReal) ≤
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop := by
  sorry

/-- **Corollary 1.2 (`conj`)**: Resolves Conjecture 8.2 of Goel (2026) for every `d ≥ 2`,
every open set `Ω ⊂ ℝ^d` with `0 < |Ω| < ∞` (finite or infinite perimeter), and every `σ ≥ 1`.
Assumes `DeGiorgiBlowUpData Ω` when `Per(Ω) < ∞`, `ResolventSpectralBackground hd hΩ`,
`NieCountingBound d`, and `NieInfinitePerimeterBound d`. -/
theorem corollary_conj {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hΩ : IsFiniteVolOpen Ω)
    (hBV_of_fin : HasFinitePerimeter Ω → DeGiorgiBlowUpData Ω)
    (hBG : ResolventSpectralBackground hd hΩ)
    (hNie : NieCountingBound d)
    (hNieInf : NieInfinitePerimeterBound d)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (((1 / 4 : ℝ) * semiclassicalConst σ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal) ≤
      Filter.liminf (fun E : ℝ => normalizedRieszExcess Ω σ E) atTop := by
  sorry

end NeumannPerim.Paper
