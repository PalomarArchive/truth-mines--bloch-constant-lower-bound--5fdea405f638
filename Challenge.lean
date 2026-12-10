module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Challenge: Certified Multi-Radius Lower Bound for Bloch's Constant

This file specifies the public definition of **Bloch's constant** `blochConstant` ($\mathcal{B}$)
and four target lower-bound theorems for the standalone Lean 4 formalization establishing
$\mathcal{B} \ge \frac{44841271}{100000000} = 0.44841271$.

The definition of `blochConstant` matches `FormalConjectures/Wikipedia/Bloch.lean`
character-for-character. This package establishes lower bounds on **Bloch's constant** $\mathcal{B}$
only and does not claim any bound on Landau's constant $\mathcal{L}$.

Headline results:
* `blochConstant_ge_rational`: `(44841271 : ℝ) / 100000000 ≤ blochConstant`
  ($\mathcal{B} \ge 0.44841271$).
* `blochConstant_lower_bound_improved`: `Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant`
  ($\mathcal{B} \ge \frac{\sqrt{3}}{4} + 0.0154$).
* `blochConstant_gt_wikstrom_2026`: `Real.sqrt 3 / 4 + (153 : ℝ) / 10000 < blochConstant`
  (strictly exceeding Wikström's August 2026 lower bound $\frac{\sqrt{3}}{4} + 0.0153$).
* `blochConstant_lower_bound`: `Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant`
  (the Chen–Gauthier 1996 lower bound recorded in `FormalConjectures/Wikipedia/Bloch.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace BlochConstantLowerBound

open Metric Set

/-- The **Bloch constant** $\mathcal{B}$ is the supremum of radii `B` such that every holomorphic
function `f` on the open unit disk with `deriv f 0 = 1` maps some open subdomain `S ⊆ ball 0 1`
injectively onto an open disk of radius `B`. -/
noncomputable def blochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

/-- **Main Certified Rational Lower Bound for Bloch's Constant**:
`(44841271 : ℝ) / 100000000 ≤ blochConstant` ($\mathcal{B} \ge 0.44841271$). -/
theorem blochConstant_ge_rational :
    (44841271 : ℝ) / 100000000 ≤ blochConstant := by
  sorry

/-- **Improved Radical Lower Bound for Bloch's Constant**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154$. -/
theorem blochConstant_lower_bound_improved :
    Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant := by
  sorry

/-- **Strict Improvement over Wikström's 2026 Lower Bound**:
$\mathcal{B} > \frac{\sqrt{3}}{4} + \frac{153}{10000} = \frac{\sqrt{3}}{4} + 0.0153$. -/
theorem blochConstant_gt_wikstrom_2026 :
    Real.sqrt 3 / 4 + (153 : ℝ) / 10000 < blochConstant := by
  sorry

/-- **Chen–Gauthier Lower Bound (`FormalConjectures/Wikipedia/Bloch.lean`)**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$. -/
theorem blochConstant_lower_bound :
    Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant := by
  sorry

end BlochConstantLowerBound
