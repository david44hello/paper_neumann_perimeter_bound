<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved given cited theorems from the literature and steps of this paper's own proof (Sections 2, 4.1–4.3, and 5, listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 (`v4.37.1`) | Every theorem in the solution compiles with zero `sorry` and uses only Lean's three standard axioms | passed |
| nanoda | An independent proof checker, run alongside Comparator | passed |
| Comparator | The 5 compared theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_neumann_perimeter_bound/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Sharp Neumann Perimeter Bound Holds on Every Open Set of Finite Volume and Finite Perimeter, However Rough the Boundary

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_neumann_perimeter_bound).

Theorem numbers as in version 1 of the paper.

## Scope and Results

This Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization covers all five numbered mathematical results of the paper (`0` custom Lean `axiom` declarations, `0` `sorry`s in all proof files; all checked declarations depend only on Lean's three standard axioms):

- **Unconditional results (proved directly from Lean's three standard axioms, zero external hypotheses):**
  - **Lemma 3.1 (`NeumannPerim.Paper.lemma_comparison`)**: Full variational resolvent comparison `0 ≤ A ≤ T ≤ (1 + H_V)⁻¹` on concrete `L²(V)` and concrete weak Sobolev space `H¹(V)` for every open set `V ⊂ ℝ^d` and every self-adjoint contraction `F`, together with exact variational equivalence `neumannCount V t = resolventCount (neumannResolvent V) ((1 + t)⁻¹)` and trace monotonicity (`NeumannPerim/Proofs/Comparison.lean`).
  - **Section 4.3 flat 1D fibre integral (`NeumannPerim.fibreKernelPow_diagonal_integral`)**: Exact evaluation `∫_0^∞ r_p^{*m}(2s) ds = (1/4) κ(p)^{-2m}` for all `m ≥ 1` (`NeumannPerim/Proofs/FlatFibre.lean`, in library).
  - **Section 5 BV translation and heat-loss bounds (`NeumannPerim.volume_symmDiff_translate_le`, `NeumannPerim.heatLoss_le_mul_perimeter`)**: Complete proof of `|Ω △ (Ω + z)| ≤ 2 |z| Per(Ω)` and `H_r(Ω) ≤ C_d r Per(Ω)` from De Giorgi's distributional perimeter, plus exact dilation scaling and the non-vacuous unit-cube witness `NeumannPerim.isFiniteVolOpen_unitCube` (`NeumannPerim/Proofs/Perimeter.lean`, in library).
  - **Exact Neumann counting scaling (`NeumannPerim.neumannCount_dilateSet`)** and **layer-cake identity (`NeumannPerim.semiclassicalConst_eq_layer`)** (`NeumannPerim/Proofs/Main.lean`, in library).
- **Results proved given explicitly typed hypotheses (zero custom axioms):**
  - **Lemma 2.1 (`NeumannPerim.Paper.lemma_local`)**: Local integration formula at the reduced boundary, proved given `DeGiorgiBlowUpData Ω` (`NeumannPerim/Proofs/LocalFormula.lean`).
  - **Proposition 5.1 (`NeumannPerim.Paper.proposition_tests`)**: Sharp boundary lower bound for smooth nonincreasing compactly supported spectral test functions `q`, proved given `DeGiorgiBlowUpData Ω` and `ResolventSpectralBackground hd hΩ` (does not use Nie 2026; `NeumannPerim/Proofs/BoundaryPower.lean`, `NeumannPerim/Proofs/Tests.lean`).
  - **Theorem 1.1, finite perimeter (`NeumannPerim.Paper.theorem_main_finite_perimeter`)**: Sharp Neumann perimeter lower bound for Riesz means of every order `σ > 0` on every open set `Ω ⊂ ℝ^d` (`d ≥ 2`) with `0 < |Ω| < ∞` and `Per(Ω) < ∞`, proved given `DeGiorgiBlowUpData Ω`, `ResolventSpectralBackground hd hΩ`, and `NieCountingBound d` (`NeumannPerim/Proofs/Main.lean`).
  - **Theorem 1.1, infinite perimeter (`NeumannPerim.Paper.theorem_main_infinite_perimeter`)**: Directly applies `NieInfinitePerimeterBound d` (`[Nie, Cor. 1.2 (4)]`) for `Per(Ω) = ∞` and `σ ≥ σ_d`; proved in the library (`NeumannPerim/Paper/Statements.lean`) and omitted from `comparator.json` because it restates the cited theorem.
  - **Corollary 1.2 (`NeumannPerim.Paper.corollary_conj`)**: Proves Conjecture 8.2 of Goel (2026) for every `d ≥ 2`, every open `Ω ⊂ ℝ^d` with `0 < |Ω| < ∞` (finite or infinite perimeter), and every `σ ≥ 1`, by proving `nieThreshold d < 1` and combining both parts of Theorem 1.1 (`NeumannPerim/Proofs/Main.lean`).

## Assumptions and External Inputs

All inputs are explicit typed hypotheses in `NeumannPerim/Defs/Basic.lean` (zero custom `axiom` declarations) and are not proved in this repository:

1. **`DeGiorgiBlowUpData Ω`**: Packages De Giorgi's reduced-boundary blow-up theorem (Górny 2025, p. 21) and Galerne's covariogram derivative mass limit (Galerne 2011) together with the segment domination step argued in Lemma 2.1 of the paper.
2. **`ResolventSpectralBackground hd hΩ`**: Packages the functional-analytic trace-ideal / Hilbert–Schmidt kernel representations (`a0_trace_eq`, `aCorr_trace_eq`), tangential Plancherel half-space reduction (`halfspace_fibre_limit`) to the concrete 1D fibre integral `∫_0^∞ r_p^{*m}(2s) ds` (evaluated explicitly in `FlatFibre.lean`), and scalar Jensen compression bound (`jensen_compression`) from Sections 4.1–4.3 and 5 of the paper.
3. **`NieCountingBound d`**: Cited pointwise counting bound from Nie (2026), Theorem 1.3 (6).
4. **`NieInfinitePerimeterBound d`**: Cited infinite-perimeter bound from Nie (2026), Corollary 1.2 (4).

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [AUDIT.md](AUDIT.md), and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full reading guide and statement-by-statement map.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which installs Lean `v4.37.1` from `lean-toolchain`), then from this directory run:

```bash
lake build && lake env lean PrintAxioms.lean && lake comparator
```

Expected output:
- `Build completed successfully` with zero errors and zero warnings.
- `PrintAxioms.lean` prints all 10 declarations, each depending only on Lean's three standard axioms.
- `lake comparator` prints `Your solution is okay!` comparing the 5 theorems in `comparator.json` against `RegistryChallenge.lean`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
