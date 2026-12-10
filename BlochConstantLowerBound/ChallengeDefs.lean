module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Public Definition for the Bloch Constant Lower Bound Formalization

This module contains the exact public definition of `blochConstant` ($\mathcal{B}$) shared
byte-for-byte with `Challenge.lean` and matching `FormalConjectures/Wikipedia/Bloch.lean`.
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

end BlochConstantLowerBound
