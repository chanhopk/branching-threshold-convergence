module
public import CyclicDualPhos.Q7Root
public import CyclicDualPhos.Q7ScarceModel
public import CyclicDualPhos.Q5NoLimit
/-! Bind the inverse-chart equations to actual pool totals and tangent vectors. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical.Scarce
open Fraction

def amp (P : Chemistry) (e : ℝ) (he : 0 < e) : Chemistry :=
  {P with T := e*P.T, ht := mul_pos he P.ht}

namespace Params
variable {q d : ℝ} (p : Params q d)

def pair (hd : 0 < d) : Chemistry :=
  ⟨true,1,d,1+p.J+p.L,p.k,1,one_pos,hd,add_pos (add_pos one_pos p.jp) p.lp,p.kp,one_pos⟩
def helper (hp : 0 < p.H) : Chemistry :=
  ⟨false,1,1,2*p.H,p.H*p.k,1,one_pos,one_pos,by positivity,mul_pos hp p.kp,one_pos⟩

def left (hd : 0 < d) (r e : ℝ) (he : 0 < e) (b m : ℝ) : Node :=
  ⟨amp (p.pair hd) e he,(p.X r e,p.Y r e),(m*p.U r e b,m*p.V r e b),
    e*p.F r,e*(r*p.J),e*(r*p.L),m*e,m*e*b⟩

def right (hp : 0 < p.H) (r e : ℝ) (he : 0 < e) (c m : ℝ) : Node :=
  ⟨amp (p.helper hp) e he,(p.Z r e,0),(m*(p.C r e*c),0),
    e*(p.H*(2-r)),e*(r*p.H),0,m*e*c,0⟩

set_option maxHeartbeats 800000 in
-- Clearing both enzyme denominators in differentiated binding identities.
theorem left_ok (hd : 0 < d) {r e : ℝ} (he : 0 < e) (hr : 0 < r)
    (hu : r ≤ 1) (b m : ℝ) : (p.left hd r e he b m).Ok := by
  have hf := p.fp hu
  have hj := p.jp
  have hl := p.lp
  refine ⟨mul_pos he hf,mul_pos he (mul_pos hr hj),?_,Or.inl ⟨rfl,mul_pos he (mul_pos hr hl)⟩,
    ?_,?_,?_,?_⟩
  all_goals dsimp only [left,amp,pair,X,Y,U,V,D,B]
  · unfold F; ring
  all_goals field_simp; ring

theorem right_ok (hp : 0 < p.H) {r e : ℝ} (he : 0 < e) (hr : 0 < r)
    (hu : r ≤ 1) (c m : ℝ) : (p.right hp r e he c m).Ok := by
  have hf : 0 < 2-r := by linarith
  refine ⟨mul_pos he (mul_pos hp hf),mul_pos he (mul_pos hr hp),?_,Or.inr ⟨rfl,rfl,rfl⟩,
    ?_,?_,?_,?_⟩
  all_goals dsimp only [right,amp,helper,Z,C]
  · ring
  · field_simp; ring
  · ring
  · field_simp; ring
  · ring
end Params
theorem fixed_expand {ι : Type} [Fintype ι] (G : Graph ι) (N : ι → Node)
    (valid : ∀ i, (N i).Ok)
    (_sing : ∀ i, (N i).P.pair = false → G.q i = 1)
    (base : G.rate (fun i => (N i).f) (fun i => (N i).g) = 0)
    {s : ℝ} (hs : 0 < s)
    (mode : G.rate (fun i => (N i).df) (fun i => (N i).dg) = s • (fun i => (N i).v))
    (mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0)
    (nonzero : ∃ i, 0 < (N i).v.1) :
    G.expands (fun i => (N i).P) (∑ i, ((N i).z.1 + (N i).z.2)) := by
  let C := fun i => (N i).P
  let z := fun i => (N i).z
  let v := fun i => (N i).v
  let S := ∑ i, ((z i).1 + (z i).2)
  have h (i) := (N i).positive (valid i)
  have hz : z ∈ simplex C S := ⟨fun i => ⟨(h i).1.le,(h i).2.1,
    fun a => ((h i).2.2.2 a).1⟩,rfl⟩
  have nz : v ≠ 0 := by
    obtain ⟨i,hi⟩ := nonzero
    intro eq
    exact hi.ne' (congrArg (fun w : State ι => (w i).1) eq)
  have lin := field_linear G N valid
  have zero : field G C z = 0 := lin.1.trans base
  obtain ⟨f,g,bind,hg⟩ := field_ok G C S z hz
  exact ⟨z,v,⟨hz,f,g,bind,hg.symm.trans zero⟩,
    fun j => ⟨(h j).1,(h j).2.2.1⟩,nz,mass,fun j a => ((h j).2.2.2 a).2,
    field G C,s,field_c1 G C,field_ok G C S,zero,hs,lin.2.trans mode⟩
end CyclicDualPhos.Q5.Physical.Scarce
