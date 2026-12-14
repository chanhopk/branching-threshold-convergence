module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Ordered doublets and conservative routing. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5
open Set MeasureTheory
open scoped BigOperators Interval

variable {ι : Type} [Fintype ι]

/-- Rows receive, columns send. Both marginals of w are p.
r and o are first and terminal fluxes divided by p. -/
def power (p : ι → ℝ) (w : ι → ι → ℝ) (r o I : ι → ℝ) : ℝ :=
  ∑ i, (r i * ((∑ j, w i j * o j) - p i * r i) +
    p i * ((r i + o i)/2 - I i) * (r i - o i))

def edges (w : ι → ι → ℝ) (r o : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (r i - o j)^2

def inside (p r o : ι → ℝ) : ℝ :=
  ∑ i, p i * (r i - o i)^2

/-- A smooth extension is only needed to differentiate the horizontal primitive.
Sign and kinetic assumptions below will be imposed on physical segments only. -/
structure Flux where
  f : ℝ → ℝ → ℝ
  fx : ℝ → ℝ → ℝ
  fy : ℝ → ℝ → ℝ
  cf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)
  cx : Continuous (fun p : ℝ × ℝ => fx p.1 p.2)
  cy : Continuous (fun p : ℝ × ℝ => fy p.1 p.2)
  chain : ∀ {x y : ℝ → ℝ} {u v t : ℝ}, HasDerivAt x u t → HasDerivAt y v t →
    HasDerivAt (fun a => f (x a) (y a)) (fx (x t) (y t)*u + fy (x t) (y t)*v) t

def potential (F : Flux) (B : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∫ z in (0:ℝ)..1, x * F.f (z*x) y) + ∫ z in (0:ℝ)..y, B 0 z

open Filter Topology

/-- Normalized first and last fluxes, with a horizontal anchor. -/
structure Law where
  F : Flux
  g : ℝ → ℝ → ℝ
  gx : ℝ → ℝ → ℝ
  X : ℝ → ℝ
  cg : ∀ y, Continuous (fun x => gx x y)
  dg : ∀ x y, HasDerivAt (fun s => g s y) (gx x y) x

def Law.A (L : Law) (x y : ℝ) :=
  (L.F.fx x y + L.gx x y)/2 - L.F.fy x y

def Law.corr (L : Law) (x y : ℝ) :=
  ∫ z in L.X y..x, L.A z y

def Law.B (L : Law) (x y : ℝ) :=
  (L.F.f x y + L.g x y)/2 - L.corr x y

def Law.W (L : Law) := potential L.F L.B

/-- Ordered sites on the horizontal comparison segment. The equal-flux
branch covers singletons represented with a dummy constant second state. -/
def Law.Valid (L : Law) (x y m : ℝ) : Prop :=
  L.F.f x y = L.g x y ∨
   (L.F.f (L.X y) y = L.g (L.X y) y ∧
    ∃ a b : ℝ, 0 < b ∧ b ≤ a ∧ ∀ z ∈ [[L.X y,x]], ∃ u v s t k : ℝ,
      0 < u ∧ 0 ≤ v ∧ 0 ≤ s ∧ 0 ≤ t ∧ t ≤ m ∧ 0 < k ∧
      L.F.fx z y = k*a*u*(1+t) ∧ L.gx z y = -(k*b*u*t) ∧ L.F.fy z y = -(k*a*s*v))

def energy (L : ι → Law) (x y : ι → ℝ → ℝ) (t : ℝ) :=
  ∑ i, (L i).W (x i t) (y i t)

def bound (K x e : ℝ) := x * (e / (K+e))

/-- Local equalities along the two coordinate lines. a,b incorporate
division by the common stationary mass of a pair. No hypothesis on the
value of a partial derivative of either flux. -/
def Law.Kinetics (L : Law) (E : ℝ → ℝ → ℝ) (T K J a b x y : ℝ) : Prop :=
  0 < E x y ∧
  DifferentiableAt ℝ (fun z => E z y) x ∧
  DifferentiableAt ℝ (E x) y ∧
  (∀ᶠ z in 𝓝 x, E z y + bound K z (E z y) + bound J y (E z y) = T ∧
    L.F.f z y = a * bound K z (E z y) ∧ L.g z y = b * bound J y (E z y)) ∧
  (∀ᶠ w in 𝓝 y, E x w + bound K x (E x w) + bound J w (E x w) = T ∧
    L.F.f x w = a * bound K x (E x w) ∧ L.g x w = b * bound J w (E x w))

/-- A module either has just one flux (with constant dummy second coordinate)
or has a positive free-enzyme branch on the comparison segment. -/
def Law.Ordered (L : Law) (x y m : ℝ) : Prop :=
  L.F.f x y = L.g x y ∨
    (L.F.f (L.X y) y = L.g (L.X y) y ∧ 0 ≤ x ∧ 0 ≤ L.X y ∧ 0 ≤ y ∧
      ∃ (E : ℝ → ℝ → ℝ) (T K J a b : ℝ),
       0 < T ∧ 0 < K ∧ 0 < J ∧ 0 < b ∧ b ≤ a ∧ y/J ≤ m ∧
       ∀ z ∈ [[L.X y,x]], L.Kinetics E T K J a b z y)

/-- w(i,j) = P(i,j)*p(j), with P the routing from terminal sites to starts.
The two rates inside each Law are normalized by p(i). The path need only
satisfy the kinetic laws on the observation interval D. -/
structure Run (L : ι → Law) (p : ι → ℝ) (w : ι → ι → ℝ)
    (x y u v : ι → ℝ → ℝ) (m : ℝ) (D : Set ℝ) : Prop where
  hp : ∀ i, 0 < p i
  hw : ∀ i j, 0 ≤ w i j
  hm : 0 ≤ m
  row : ∀ i, ∑ j, w i j = p i
  col : ∀ j, ∑ i, w i j = p j
  paths : ∀ j i, Relation.ReflTransGen (fun a b => 0 < w b a) j i
  hu : ∀ i, Continuous (u i)
  hv : ∀ i, Continuous (v i)
  hx : ∀ i a, HasDerivAt (x i) (u i a) a
  hy : ∀ i a, HasDerivAt (y i) (v i a) a
  cb : ∀ i, Continuous ((L i).B 0)
  ordered : ∀ t ∈ D, ∀ i, (L i).Ordered (x i t) (y i t) m
  du : ∀ t ∈ D, ∀ i, u i t = (∑ j, w i j * (L j).g (x j t) (y j t)) -
        p i * (L i).F.f (x i t) (y i t)
  dv : ∀ t ∈ D, ∀ i, v i t = p i * ((L i).F.f (x i t) (y i t) - (L i).g (x i t) (y i t))

abbrev State (ι : Type) := ι → ℝ × ℝ

def value (L : ι → Law) (z : State ι) := ∑ i, (L i).W (z i).1 (z i).2

def firstFlux (L : ι → Law) (z : State ι) := fun i => (L i).F.f (z i).1 (z i).2

def lastFlux (L : ι → Law) (z : State ι) := fun i => (L i).g (z i).1 (z i).2

def common (L : ι → Law) (z : State ι) : Prop :=
  ∀ i j, firstFlux L z i = lastFlux L z j

def penalty (L : ι → Law) (p : ι → ℝ) (w : ι → ι → ℝ) (m : ℝ) (z : State ι) :=
  edges w (firstFlux L z) (lastFlux L z) / 2 +
  1 / (2 * (1 + 2 * m)) * inside p (firstFlux L z) (lastFlux L z)

def Orbit (L : ι → Law) (p : ι → ℝ) (w : ι → ι → ℝ) (m : ℝ)
    (K : Set (State ι)) (f : ℝ → State ι) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), f t ∈ K) ∧
  ∃ u v, Run L p w (fun i t => (f t i).1) (fun i t => (f t i).2) u v m (Ici 0)

/-- Inverse flux law for one physical pool. a and b are the stationary
weight divided by the respective catalytic rates. For a singleton b = 0. -/
structure Pool where
  T : ℝ
  a : ℝ
  b : ℝ
  K : ℝ
  J : ℝ
  hT : 0 < T
  ha : 0 < a
  hb : 0 ≤ b
  hK : 0 < K
  hJ : 0 < J

def Pool.free (P : Pool) (r o : ℝ) := P.T - (P.a * r + P.b * o)

def Pool.state (P : Pool) (r o : ℝ) :=
  (P.a * r * (1 + P.K / P.free r o), P.b * o * (1 + P.J / P.free r o))

def Compatible (L : ι → Law) (P : ι → Pool) (S : ℝ) (z : State ι) : Prop :=
  (∑ i, ((z i).1 + (z i).2)) = S ∧
    ∀ i, let r := firstFlux L z i
         let o := lastFlux L z i
         0 ≤ r ∧ 0 ≤ o ∧ 0 < (P i).free r o ∧ z i = (P i).state r o

end CyclicDualPhos.Q5
