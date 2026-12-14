module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Physical equilibrium and variational equations of two identical copies.
First and helper catalytic rates are one in the chosen time unit. The
private site, including its enzyme, is absent when q = 1. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Fraction

/-- Pair free enzyme is one. Complex amounts are J,L. Dissociation constants
are k,1. The other copy supplies its terminal product to this copy.
X,Y,Z denote free plus bound substrate, not free substrate. At the
private site the complex and free enzyme both have amount H and K = 1. -/
def Steady (q d k J L H X Y Z : ℝ) : Prop :=
  0 < k ∧ 0 < J ∧ 0 < L ∧ J < X ∧ L < Y ∧
  X - J = k * J ∧ Y - L = L ∧
  H + d * L - J = 0 ∧ q * J - d * L = 0 ∧ (1 - q) * J - H = 0 ∧
  ((q = 1 ∧ H = 0 ∧ Z = 0) ∨
   (q < 1 ∧ 0 < H ∧ H < Z ∧ H * (Z - H) = H))

/-- Opposite variations on the two copies preserve total substrate.
Pair-complex variations are 1 and b, hence free enzyme varies by -(1+b).
The helper complex varies by c. u,v,w are the total-site variations.
The last two equations are conditional because there is no private site
at q = 1. No matrix determinant or sign-test hypothesis. -/
def Growing (q d k J L H X Y Z : ℝ) : Prop :=
  ∃ s b c u v w : ℝ,
    0 < s ∧ 0 < u ∧
    (u - 1) - (X - J) * (1 + b) = k ∧
    (v - b) - (Y - L) * (1 + b) = b ∧
    s * u = c - d * b - 1 ∧
    s * v = q - d * b ∧
    ((q = 1 ∧ c = 0 ∧ w = 0) ∨
     (q < 1 ∧ H * (w - c) - (Z - H) * c = c ∧ s * w = (1 - q) - c))

end CyclicDualPhos.Q5.Fraction
