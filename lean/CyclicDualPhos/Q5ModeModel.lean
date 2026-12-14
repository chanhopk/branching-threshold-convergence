module
public import CyclicDualPhos.Q5GraphModel
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! An expanding equilibrium of the physical vector field on the
same graph and with the same parameters as a convergent smaller class. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Fraction
variable {ι : Type} [Fintype ι]

def Graph.expands (G : Graph ι) (C : ι → Chemistry) (S : ℝ) : Prop :=
  ∃ z v : State ι, G.steady C S z ∧ interiorState C z ∧
    v ≠ 0 ∧ (∑ i, ((v i).1 + (v i).2)) = 0 ∧
    (∀ i, (C i).pair = false → (v i).2 = 0) ∧
    ∃ (W : State ι → State ι) (s : ℝ), ContDiff ℝ 1 W ∧
      (∀ a ∈ simplex C S, ∃ f g,
        (∀ i, binding (C i) (a i).1 (a i).2 (f i) (g i)) ∧ W a = G.rate f g) ∧
      W z = 0 ∧ 0 < s ∧ fderiv ℝ W z v = s • v

end CyclicDualPhos.Q5.Physical
