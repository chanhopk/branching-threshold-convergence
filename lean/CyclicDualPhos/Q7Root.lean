module
public import CyclicDualPhos.Q7Load
/-! A genuine positive rate from a sign change at fixed high mass. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical.Scarce.Params
open Set
variable {q d : ℝ} (p : Params q d)

theorem mode (hq : 0 < q) (hd : 0 < d) {r e : ℝ} (hr : 0 < r)
    (hu : r ≤ 1) (he : 0 < e) (hn : p.R r e 1 < 0) :
    ∃ t b c : ℝ, 0 < t ∧ 0 < p.U r e b ∧
      t*p.U r e b = c-d*b-1 ∧ t*p.V r e b = q-d*b ∧
      t*(p.C r e*c) = 1-q-c ∧ (q = 1 → c = 0) := by
  obtain ⟨a,b,c⟩ := p.good hd hr hu he.le
  have cont : ContinuousOn (p.R r e) (Icc 0 1) := by
    intro t ht
    have ht0 := ht.1
    apply ContinuousAt.continuousWithinAt
    unfold R U beta chi
    fun_prop (disch := positivity)
  have zero : p.R r e 0 = 2*q := by
    simp [R,beta,chi]
    field_simp
    ring
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' zero_le_one cont
    (show (0:ℝ) ∈ Icc (p.R r e 1) (p.R r e 0) from ⟨hn.le,by rw [zero]; positivity⟩)
  have tp : 0 < t := lt_of_le_of_ne ht.1 (by intro h; rw [← h,zero] at eq; linarith)
  have bp : 0 < 1+p.beta r e t := by
    unfold beta
    have h : 0 < d+t*(p.D r e+p.B r) := by positivity
    field_simp
    linarith [mul_pos tp a]
  refine ⟨t,p.beta r e t,p.chi r e t,tp,?_,?_,?_,?_,?_⟩
  · have hj := p.jp
    have hk := p.kp
    have hf := p.fp hu
    unfold U
    positivity
  · unfold R at eq
    linarith only [eq]
  · have h := div_mul_cancel₀ (q-t*p.B r)
      (show d+t*(p.D r e+p.B r) ≠ 0 by positivity)
    change p.beta r e t * _ = _ at h
    unfold V
    linarith only [h]
  · have h := div_mul_cancel₀ (1-q) (show 1+t*p.C r e ≠ 0 by positivity)
    change p.chi r e t * _ = _ at h
    linarith only [h]
  · intro h
    simp [chi,h]

end CyclicDualPhos.Q5.Physical.Scarce.Params
