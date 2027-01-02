# Audit Summary

Theorem numbers as in version 1 of *The Sharp Neumann Perimeter Bound Holds on Every Open Set of Finite Volume and Finite Perimeter, However Rough the Boundary*.

## Axiom and Placeholder Summary

- **Toolchain:** Lean `v4.37.1`, Mathlib `v4.37.1`
- **Custom Lean `axiom` declarations:** `0`
- **`sorry` in solution/library files:** `0` (`RegistryChallenge.lean` contains the `5` expected placeholder theorems for `lake comparator`)
- **Axioms used by all 10 checked declarations in `PrintAxioms.lean`:** `[propext, Classical.choice, Quot.sound]` only

## Declaration Table

| Declaration | Paper Location | Status | Explicit Typed Hypotheses Beyond Paper Premises | Comparator |
|---|---|---|---|---|
| `NeumannPerim.Paper.lemma_comparison` | Lemma 3.1 (`comparison`) | PROVED | None (zero external hypotheses) | yes |
| `NeumannPerim.Paper.lemma_local` | Lemma 2.1 (`local`) | PROVED GIVEN | `DeGiorgiBlowUpData Ω` | yes |
| `NeumannPerim.Paper.proposition_tests` | Proposition 5.1 (`tests`) | PROVED GIVEN | `DeGiorgiBlowUpData Ω`, `ResolventSpectralBackground hd hΩ` | yes |
| `NeumannPerim.Paper.theorem_main_finite_perimeter` | Theorem 1.1 (`main`, `Per(Ω) < ∞`) | PROVED GIVEN | `DeGiorgiBlowUpData Ω`, `ResolventSpectralBackground hd hΩ`, `NieCountingBound d` | yes |
| `NeumannPerim.Paper.theorem_main_infinite_perimeter` | Theorem 1.1 (`main`, `Per(Ω) = ∞`) | CITED | `NieInfinitePerimeterBound d` (`[Nie, Cor. 1.2 (4)]`) | no (in library) |
| `NeumannPerim.Paper.corollary_conj` | Corollary 1.2 (`conj`) | PROVED GIVEN | `HasFinitePerimeter Ω → DeGiorgiBlowUpData Ω`, `ResolventSpectralBackground hd hΩ`, `NieCountingBound d`, `NieInfinitePerimeterBound d` | yes |
| `NeumannPerim.fibreKernelPow_diagonal_integral` | Section 4.3 | PROVED | None (zero external hypotheses) | no (in library) |
| `NeumannPerim.heatLoss_le_mul_perimeter` | Section 5, eq. (5.1) | PROVED | None (zero external hypotheses) | no (in library) |
| `NeumannPerim.neumannCount_dilateSet` | Section 1.3 / 5 | PROVED | None (zero external hypotheses) | no (in library) |
| `NeumannPerim.isFiniteVolOpen_unitCube` | Non-vacuous witness | PROVED | None (zero external hypotheses) | no (in library) |

## Explicit Input Structures and Cited Propositions

1. **`DeGiorgiBlowUpData Ω`** (`NeumannPerim/Defs/Basic.lean`): packages De Giorgi's reduced-boundary blow-up theorem (`[BV, p. 21]`) and Galerne's segment domination / covariogram derivative mass limit (`[Galerne, 2011]`), including the segment domination step argued in Lemma 2.1 of the paper.
2. **`ResolventSpectralBackground hd hΩ`** (`NeumannPerim/Defs/Basic.lean`): packages the functional-analytic trace-ideal, Hilbert–Schmidt kernel representation (`a0_trace_eq`, `aCorr_trace_eq`), tangential Plancherel half-space reduction (`halfspace_fibre_limit` to the concrete 1D fibre integral `∫_0^∞ r_p^{*m}(2s) ds`, which `FlatFibre.lean` evaluates explicitly in Lean to `(1/4) κ(p)^{-2m}`), and scalar Jensen compression bound (`jensen_compression`) from Sections 4.1–4.3 and 5 of the paper.
3. **`NieCountingBound d`** (`NeumannPerim/Defs/Basic.lean`): Nie (2026), Theorem 1.3, equation (6) — pointwise lower bound for `N(V, t)` with remainder `3500 d H_{1/√t}(V)`.
4. **`NieInfinitePerimeterBound d`** (`NeumannPerim/Defs/Basic.lean`): Nie (2026), Corollary 1.2, equation (4) — infinite-perimeter lower limit `+∞` for `σ ≥ σ_d = 1/2 - 10⁻¹⁰ / (d log(2d))`.
