# What to Read

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Theorem numbers as in version 1 of *The Sharp Neumann Perimeter Bound Holds on Every Open Set of Finite Volume and Finite Perimeter, However Rough the Boundary*.

## Reading Order

1. **`NeumannPerim/Defs/Basic.lean`** — All core definitions used in the compared statements live in this single file:
   - Euclidean geometry, dilation `dilateSet`, shifts `shiftSet`, half-spaces `halfSpace`, Lebesgue volume `vol`, `IsFiniteVolOpen`, and De Giorgi distributional perimeter `perimeter` / `HasFinitePerimeter` / `perReal`.
   - Semiclassical Weyl constants `semiclassicalConst`, Gaussian heat kernel `heatKernel`, free heat loss `heatLoss`, Nie's threshold `nieThreshold`, and the concrete 1D fibre kernel `fibreKernel` and its iterated convolutions `fibreKernelPow`.
   - Concrete `L²(U)` (`L2Space`), concrete weak Sobolev space `H¹(U)` (`H1Submodule` / `H1Space`) defined as the closed graph subspace of `L²(U) × L²(U)^d` via smooth compactly supported test functions, concrete Neumann resolvent `(1 + H_U)⁻¹ = ι_U ∘ ι_U^*` (`neumannResolvent`), free resolvent `R = (1 - Δ)⁻¹`, and the Lemma 3.1 comparison operators `A_on`, `J_on`, `B_on`, `C_on`, `S_on`, `T_on`.
   - Variational spectral counting function `neumannCount`, Neumann Riesz means `neumannRieszMean`, spectral averages `neumannSpecTrace` / `opSpecTrace`, and extended-real normalized excesses `normalizedRieszExcess` / `normalizedTestExcess`.
   - The four explicit typed input structures/predicates (`DeGiorgiBlowUpData`, `ResolventSpectralBackground`, `NieCountingBound`, `NieInfinitePerimeterBound`). No custom `axiom` declarations exist anywhere in the project.

2. **`NeumannPerim/Proofs/Comparison.lean`** (zero external hypotheses) — Proves **Lemma 3.1 (`lemma_comparison`)** completely from first principles on concrete `H¹(V)` and `L²(V)`, together with the exact variational equivalence `neumannCount V t = resolventCount (neumannResolvent V) ((1 + t)⁻¹)` and trace monotonicity `opSpecTrace T f ≤ neumannSpecTrace V q`.

3. **`NeumannPerim/Proofs/FlatFibre.lean`** (zero external hypotheses) — Proves the Section 4.3 one-dimensional reflected-resolvent calculation `fibreKernelPow_diagonal_integral` (`∫_0^∞ r_p^{*m}(2s) ds = (1/4) κ(p)^{-2m}` for every `m ≥ 1`), `fibre_rank_one_hs_norm_sq` (`1/(8κ²)`), and the reflection kernel identity `fibre_reflection_kernel_eq`.

4. **`NeumannPerim/Proofs/Perimeter.lean`** (zero external hypotheses) — Proves volume and De Giorgi perimeter dilation scaling, the BV translation estimate `|Ω △ (Ω + z)| ≤ 2 ‖z‖ Per(Ω)` (`volume_symmDiff_translate_le`), the Gaussian heat-loss bound `H_r(Ω) ≤ C_d r Per(Ω)` (`heatLoss_le_mul_perimeter`), and the non-vacuous concrete witness `isFiniteVolOpen_unitCube` (`(0, 1)^d`).

5. **`NeumannPerim/Proofs/LocalFormula.lean`** — Proves **Lemma 2.1 (`lemma_local`)** and half-space integrability `integrableOn_halfSpace_of_localMajorant` from `DeGiorgiBlowUpData Ω`, including explicit Householder reflections, slab volume estimates, hyperplane measure zero, local `L¹` continuity of `b(V)`, dominated convergence, and Fubini–Tonelli swaps.

6. **`NeumannPerim/Proofs/BoundaryPower.lean`** — Combines Lemma 2.1 and `fibreKernelPow_diagonal_integral` to prove the Section 4 iterated boundary limits `compression_power_limit`, `correction_power_limit`, `power_inner_limit`, and `power_outer_limit` (eq. (4.1)).

7. **`NeumannPerim/Proofs/Tests.lean`** — Proves **Proposition 5.1 (`proposition_tests`)** via the smooth resolvent transform `testTransform`, weighted Weierstrass polynomial approximation `exists_poly_approx_high_deg`, exact finite nondecreasing trace decompositions, Lemma 3.1 trace comparison, scalar Jensen on `A_V`, and the iterated limits `h → 0⁺`, `ε → 0⁺`, `η → 0⁺`.

8. **`NeumannPerim/Proofs/Main.lean`** — Proves exact counting-function scaling `neumannCount_dilateSet`, the layer-cake identity `semiclassicalConst_eq_layer`, smooth lower `L¹` bump approximation `exists_smooth_lower_weight`, eq. (5.1) (`nie_lower_bound_scaled`), **Theorem 1.1** (`theorem_main_finite_perimeter`, `theorem_main_infinite_perimeter`), and **Corollary 1.2** (`corollary_conj`).

9. **`NeumannPerim/Paper/Statements.lean`**, **`RegistryChallenge.lean`**, **`RegistrySolution.lean`**, **`comparator.json`**, and **`PrintAxioms.lean`** — Export the public theorem roster and machine-verification entry points.

## Explicit Inputs and Boundaries

- **Cited literature inputs (passed as typed hypotheses, zero custom axioms):**
  - `[BV, p. 21]` (Górny, *Functions of Bounded Variation and Their Applications*, 2025): De Giorgi's reduced-boundary blow-up theorem (`DeGiorgiBlowUpData`).
  - `[Galerne, 2011]` (*Image Anal. Stereol.* **30**, 39–51): covariogram derivative mass limit (`DeGiorgiBlowUpData`).
  - `[Nie, 2026]` (*Sharp Neumann Riesz means below order one half on arbitrary open sets*, v1.0): Theorem 1.3 (6) (`NieCountingBound`) and Corollary 1.2 (4) (`NieInfinitePerimeterBound`).
- **Functional-analytic steps of Sections 2, 4.1–4.3, and 5 packaged inside typed input structures:**
  - `DeGiorgiBlowUpData.segment_approx` packages the distributional segment domination argued in Lemma 2.1 alongside Galerne's mass limit.
  - `ResolventSpectralBackground` packages the Hilbert–Schmidt cyclic/column trace representations (`a0_trace_eq`, `aCorr_trace_eq`), tangential Plancherel reduction (`halfspace_fibre_limit`) to the concrete 1D fibre integral `∫_0^∞ r_p^{*m}(2s) ds` (whose exact evaluation `(1/4) κ(p)^{-2m}` is proved in `FlatFibre.lean`), and scalar Jensen on the compressed resolvent (`jensen_compression`).

## Independent Verification Checks

- **Lean 4 (`v4.37.1`)**: `lake build` compiles the entire library and `RegistrySolution` with zero errors, zero warnings, and zero `sorry`s; `lake env lean PrintAxioms.lean` confirms every headline theorem depends only on Lean's three standard axioms.
- **Comparator (`lake comparator`)**: independently verifies that the 5 compared theorems in `RegistrySolution` match the declarations in `RegistryChallenge` and use only Lean's three standard axioms.
- **nanoda**: independent Rust kernel type-checker run via Comparator (bundled `0.4.31` and standalone `0.4.32`).
