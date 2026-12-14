module
public import CyclicDualPhos.Q5Bypass
/-! Scaled binding chart. The zero-scale extension is only algebraic. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical.Scarce
open Set Filter Topology Fraction

structure Params (q d : ℝ) where
  J : ℝ
  L : ℝ
  k : ℝ
  jp : 0 < J
  lp : 0 < L
  kp : 0 < k
  bal : d*L = q*J

variable {q d : ℝ}
namespace Params
variable (p : Params q d)

def H := (1-q)*p.J
def F (r : ℝ) := 1+(1-r)*(p.J+p.L)
def X (r e : ℝ) := r*p.J*(e+p.k/p.F r)
def Y (r e : ℝ) := r*p.L*(e+1/p.F r)
def Z (r e : ℝ) := r*p.H*(e+p.k/(2-r))
def mass (r e : ℝ) := 2*(p.X r e+p.Y r e+p.Z r e)
def D (r e : ℝ) := e+1/p.F r
def B (r : ℝ) := r*p.L/(p.F r)^2
def C (r e : ℝ) := e+2*p.k/(2-r)^2
def beta (r e t : ℝ) := (q-t*p.B r)/(d+t*(p.D r e+p.B r))
def chi (r e t : ℝ) := (1-q)/(1+t*p.C r e)
def U (r e b : ℝ) := e+p.k/p.F r+p.k*r*p.J/(p.F r)^2*(1+b)
def V (r e b : ℝ) := p.D r e*b+p.B r*(1+b)
def R (r e t : ℝ) := t*p.U r e (p.beta r e t)+1+d*p.beta r e t-p.chi r e t

theorem fp {r : ℝ} (hr : r ≤ 1) : 0 < p.F r := by
  unfold F
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hr)
    (add_pos p.jp p.lp).le)

theorem good (_hd : 0 < d) {r e : ℝ} (hr : 0 < r) (hu : r ≤ 1) (he : 0 ≤ e) :
    0 < p.D r e ∧ 0 < p.B r ∧ 0 < p.C r e := by
  have hf := p.fp hu
  have hl := p.lp
  have hk := p.kp
  have h2 : 0 < 2-r := by linarith
  unfold D B C
  exact ⟨by positivity,by positivity,by positivity⟩

theorem neg_open (hd : 0 < d) (hn : p.R 1 0 1 < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (1,0), p.R z.1 z.2 1 < 0 := by
  obtain ⟨a,b,c⟩ := p.good hd one_pos le_rfl (le_refl 0)
  have hden : d + 1*(p.D 1 0+p.B 1) ≠ 0 := by positivity
  have hden' : 1 + 1*p.C 1 0 ≠ 0 := by positivity
  have hc : ContinuousAt (fun z : ℝ × ℝ => p.R z.1 z.2 1) (1,0) := by
    unfold R U beta chi D B C F
    fun_prop (disch := first | exact hden | exact hden' | norm_num <;> positivity)
  exact hc.eventually (gt_mem_nhds hn)

end Params

theorem choose_params (hq : 0 < q) (bad : q < d) :
    ∃ p : Params q d, p.R 1 0 1 < 0 := by
  have hd := hq.trans bad
  obtain ⟨L,hL,hneg⟩ : ∃ L : ℝ, 0 < L ∧ q + d*((q-L)/(d+(1+L))) < 0 := by
    let L := (q*(2*d+1)+1)/(d-q)
    have h : 0 < d-q := sub_pos.mpr bad
    have hl : 0 < L := by unfold L; positivity
    refine ⟨L,hl,?_⟩
    have eq : L*(d-q) = q*(2*d+1)+1 := div_mul_cancel₀ _ h.ne'
    have hp : 0 < d+(1+L) := by positivity
    field_simp
    linarith only [eq]
  let J := d*L/q
  have hj : 0 < J := by unfold J; positivity
  let b := (q-L)/(d+(1+L))
  let f := fun k : ℝ => k+k*J*(1+b)+1+d*b-(1-q)/(1+2*k)
  have cont : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have fn : f 0 < 0 := by change q + d*b < 0 at hneg; simp [f]; linarith
  obtain ⟨k,hk,neg⟩ := ((show ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k from self_mem_nhdsWithin).and
    (right_negative cont fn)).exists
  let p : Params q d := ⟨J,L,k,hj,hL,hk,by unfold J; field_simp⟩
  refine ⟨p,?_⟩
  simpa [Params.R,Params.U,Params.beta,Params.B,Params.D,Params.chi,Params.C,
    Params.F,p,f,b,show (2:ℝ)-1=1 by norm_num] using neg

end CyclicDualPhos.Q5.Physical.Scarce
