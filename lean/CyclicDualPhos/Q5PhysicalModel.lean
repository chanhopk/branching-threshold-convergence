module
public import CyclicDualPhos.Q5FractionModel

/-! Total coordinates, algebraic binding and the constrained physical ODE. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Set Fraction
variable {ι : Type} [Fintype ι]

/-- The second coordinate at a singleton is padding. -/
def simplex (C : ι → Chemistry) (S : ℝ) : Set (State ι) :=
  {z | (∀ i, 0 ≤ (z i).1 ∧ 0 ≤ (z i).2 ∧ ((C i).pair = false → (z i).2 = 0)) ∧
    (∑ i, ((z i).1 + (z i).2)) = S}

/-- f,g are actual, unnormalized catalytic fluxes. The two uses in a pair
have a common free enzyme e. A singleton emits only one flux, duplicated
for the routing notation, and has no second complex. -/
def binding (c : Chemistry) (x y f g : ℝ) : Prop :=
  ∃ e, 0 < e ∧ e + bound c.K x e + bound c.J y e = c.T ∧
    f = c.c₁ * bound c.K x e ∧ g = (if c.pair then c.c₂ * bound c.J y e else f)

def rate (R : Routing ι) (f g : ι → ℝ) : State ι :=
  fun i => (R.input (fun j => f j / R.p j) (fun j => g j / R.retained j) i - f i,
    R.q i * f i - g i)

/-- Physical solutions are specified on nonnegative times only. -/
def Solution (R : Routing ι) (C : ι → Chemistry) (S : ℝ) (z : ℝ → State ι) : Prop :=
  ∀ t ∈ Ici (0:ℝ), z t ∈ simplex C S ∧ ∃ f g,
    (∀ i, binding (C i) (z t i).1 (z t i).2 (f i) (g i)) ∧
    HasDerivWithinAt z (rate R f g) (Ici 0) t

def SteadyState (R : Routing ι) (C : ι → Chemistry) (S : ℝ) (z : State ι) : Prop :=
  z ∈ simplex C S ∧ ∃ f g, (∀ i, binding (C i) (z i).1 (z i).2 (f i) (g i)) ∧
    rate R f g = 0

def interiorState (C : ι → Chemistry) (z : State ι) : Prop :=
  ∀ i, 0 < (z i).1 ∧ ((C i).pair = true → 0 < (z i).2)

def Limits (R : Routing ι) (C : ι → Chemistry) (S : ℝ) : Prop :=
  ∃ z, SteadyState R C S z ∧ interiorState C z ∧
    (∀ w, SteadyState R C S w → w = z) ∧
    ∀ a ∈ simplex C S, (∃ f, Solution R C S f ∧ f 0 = a) ∧
      ∀ f, Solution R C S f → f 0 = a → Filter.Tendsto f Filter.atTop (nhds z)

end CyclicDualPhos.Q5.Physical
