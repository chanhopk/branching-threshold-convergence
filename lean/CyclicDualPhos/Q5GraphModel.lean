module
public import CyclicDualPhos.Q5PhysicalModel

/-! An unweighted description. Columns send fractions of the actual flux. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Set Fraction
variable {ι : Type} [Fintype ι]

/-- Each first exit sends q to the second position. A sends the rest
to module starts, B distributes the full last exit to starts.
A singleton is represented by q=1 and identical first and last flux. -/
structure Graph (ι : Type) [Fintype ι] where
  q : ι → ℝ
  A : ι → ι → ℝ
  B : ι → ι → ℝ
  hq : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ 1
  ha : ∀ i j, 0 ≤ A i j
  hb : ∀ i j, 0 ≤ B i j
  split : ∀ j, (∑ i, A i j) = 1 - q j
  term : ∀ j, (∑ i, B i j) = 1
  paths : ∀ j i, Relation.ReflTransGen (fun a b => 0 < A b a + B b a) j i

def Graph.rate (G : Graph ι) (f g : ι → ℝ) : State ι :=
  fun i => ((∑ j, (G.A i j * f j + G.B i j * g j)) - f i, G.q i * f i - g i)

def Graph.sol (G : Graph ι) (C : ι → Chemistry) (S : ℝ) (z : ℝ → State ι) : Prop :=
  ∀ t ∈ Ici (0:ℝ), z t ∈ simplex C S ∧ ∃ f g,
    (∀ i, binding (C i) (z t i).1 (z t i).2 (f i) (g i)) ∧
    HasDerivWithinAt z (G.rate f g) (Ici 0) t

def Graph.steady (G : Graph ι) (C : ι → Chemistry) (S : ℝ) (z : State ι) : Prop :=
  z ∈ simplex C S ∧ ∃ f g, (∀ i, binding (C i) (z i).1 (z i).2 (f i) (g i)) ∧
    G.rate f g = 0

def Graph.limits (G : Graph ι) (C : ι → Chemistry) (S : ℝ) : Prop :=
  ∃ z, G.steady C S z ∧ interiorState C z ∧
    (∀ w, G.steady C S w → w = z) ∧
    ∀ a ∈ simplex C S, (∃ f, G.sol C S f ∧ f 0 = a) ∧
      ∀ f, G.sol C S f → f 0 = a → Filter.Tendsto f Filter.atTop (nhds z)

end CyclicDualPhos.Q5.Physical
