module
public import CyclicDualPhos.Q5Model

/-! Fixed routing and physical parameters for a retained fraction. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Fraction
open Set
open scoped Interval

/-- A and B carry stationary mass, not raw fractions. The first site
sends q*p to its own second site, which has no other inflow. Each column
of A sends the rest to module starts. B routes the terminal products. -/
structure Routing (ι : Type) [Fintype ι] where
  p : ι → ℝ
  q : ι → ℝ
  A : ι → ι → ℝ
  B : ι → ι → ℝ
  hp : ∀ i, 0 < p i
  hq : ∀ i, 0 < q i
  upper : ∀ i, q i ≤ 1
  ha : ∀ i j, 0 ≤ A i j
  hb : ∀ i j, 0 ≤ B i j
  split : ∀ j, (∑ i, A i j) = (1 - q j) * p j
  term : ∀ j, (∑ i, B i j) = q j * p j
  row : ∀ i, (∑ j, (A i j + B i j)) = p i
  paths : ∀ j i, Relation.ReflTransGen (fun a b => 0 < A b a + B b a) j i

structure Chemistry where
  pair : Bool
  c₁ : ℝ
  c₂ : ℝ
  T : ℝ
  K : ℝ
  J : ℝ
  first : 0 < c₁
  second : 0 < c₂
  ht : 0 < T
  hk : 0 < K
  hj : 0 < J

/-- Coefficients are always tied to the same pool and the same exit rates.
A singleton has a fixed zero second coordinate and a duplicate output. -/
def SiteLaw (C : Chemistry) (L : Law) (p q x y m : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧
  if C.pair then
    L.F.f (L.X y) y = L.g (L.X y) y ∧ 0 ≤ L.X y ∧ y / C.J ≤ m ∧
    ∃ E, ∀ z ∈ [[L.X y, x]], L.Kinetics E C.T C.K C.J (C.c₁ / p) (C.c₂ / (q * p)) z y
  else
    q = 1 ∧ y = 0 ∧ L.F.f x y = L.g x y ∧
    ∃ e, 0 < e ∧ e + bound C.K x e = C.T ∧ L.F.f x y = C.c₁ / p * bound C.K x e

variable {ι : Type} [Fintype ι]

def Routing.retained (R : Routing ι) := fun i => R.q i * R.p i

def Routing.input (R : Routing ι) (r o : ι → ℝ) (i : ι) :=
  ∑ j, (R.A i j * r j + R.B i j * o j)

def cost (R : Routing ι) (L : ι → Law) (m : ℝ) (z : State ι) :=
  let r := firstFlux L z
  let o := lastFlux L z
  edges R.A r r / 2 + edges R.B r o / 2 +
    1 / (2 * (1 + 2 * m)) * inside R.retained r o

def Realized (R : Routing ι) (L : ι → Law) (C : ι → Chemistry) (S m : ℝ)
    (K : Set (State ι)) : Prop :=
  ∀ z ∈ K, (∑ i, ((z i).1 + (z i).2)) = S ∧
    ∀ i, SiteLaw (C i) (L i) (R.p i) (R.q i) (z i).1 (z i).2 m

def Ordered (R : Routing ι) (C : ι → Chemistry) : Prop :=
  ∀ i, (C i).pair = true → (C i).c₂ ≤ R.q i * (C i).c₁

/-- dynamics does not assume order, an energy estimate or a limit. -/
structure Flow (R : Routing ι) (L : ι → Law) (K : Set (State ι)) (f : ℝ → State ι) : Prop where
  stays : ∀ t ∈ Ici (0 : ℝ), f t ∈ K
  smooth : ∃ u v : ι → ℝ → ℝ,
    (∀ i, Continuous (u i)) ∧ (∀ i, Continuous (v i)) ∧
    (∀ i t, HasDerivAt (fun a => (f a i).1) (u i t) t) ∧
    (∀ i t, HasDerivAt (fun a => (f a i).2) (v i t) t) ∧
    ∀ t ∈ Ici (0 : ℝ), ∀ i,
      let r := firstFlux L (f t)
      let o := lastFlux L (f t)
      u i t = R.input r o i - R.p i * r i ∧
      v i t = R.retained i * (r i - o i)

end CyclicDualPhos.Q5.Fraction
