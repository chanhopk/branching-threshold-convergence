module
public import CyclicDualPhos.Q7Chart
/-! Fix the total at the zero-scale chart value before choosing any enzyme scale. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical.Scarce.Params
open Set Filter Topology
variable {q d : ℝ} (p : Params q d)

theorem hnn (hu : q ≤ 1) : 0 ≤ p.H := mul_nonneg (sub_nonneg.mpr hu) p.jp.le

theorem mass0 (hu : q ≤ 1) : 0 < p.mass 1 0 := by
  have hh := p.hnn hu
  have hj := p.jp
  have hl := p.lp
  have hk := p.kp
  norm_num [mass,X,Y,Z,F]
  positivity

theorem left_mass (hu : q ≤ 1) {r : ℝ} (hr : 0 < r) (hl : r < 1) :
    p.mass r 0 < p.mass 1 0 := by
  have hf : 1 < p.F r := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hl) (add_pos p.jp p.lp))
  have hg : 1 < 2-r := by linarith
  have a (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 < y) :
      r*x*(y/p.F r) < x*y := by
    apply mul_lt_mul_of_pos_right (show r*x < x by nlinarith) (div_pos hy (p.fp hl.le)) |>.trans_le
    exact mul_le_mul_of_nonneg_left (div_le_self hy.le hf.le) hx.le
  have z : r*p.H*(p.k/(2-r)) ≤ p.H*p.k :=
    mul_le_mul (mul_le_of_le_one_left (p.hnn hu) hl.le) (div_le_self p.kp.le hg.le)
      (div_nonneg p.kp.le (by linarith)) (p.hnn hu)
  have h1 : p.F 1 = 1 := by simp [F]
  simp only [mass,X,Y,Z,zero_add,one_mul,h1,div_one,show (2:ℝ)-1=1 by norm_num]
  linarith only [a p.J p.jp p.k p.kp,a p.L p.lp 1 one_pos,z]

theorem fixed (hu : q ≤ 1) (hd : 0 < d) (hn : p.R 1 0 1 < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ p.mass r e = p.mass 1 0 ∧ p.R r e 1 < 0 := by
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp (p.neg_open hd hn)
  obtain ⟨a,ha,ha1⟩ := exists_between (show max 0 (1-δ) < (1:ℝ) by
    exact max_lt one_pos (by linarith))
  obtain ⟨ap,ad⟩ := max_lt_iff.mp ha
  have cm : ContinuousAt (p.mass a) 0 := by unfold mass X Y Z; fun_prop
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), p.mass a e < p.mass 1 0 :=
    cm.eventually (gt_mem_nhds (p.left_mass hu ap ha1))
  obtain ⟨η,hη,small⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro e he hb
  obtain ⟨ed,ee⟩ := lt_min_iff.mp hb
  have le : p.mass a e < p.mass 1 0 := small (by simpa [Real.dist_eq,abs_of_pos he] using ee)
  have ge : p.mass 1 0 ≤ p.mass 1 e := by
    have hj := mul_pos p.jp he
    have hl := mul_pos p.lp he
    have hh := mul_nonneg (p.hnn hu) he.le
    simp only [mass,X,Y,Z,one_mul,zero_add]
    linarith
  have cont : ContinuousOn (fun r => p.mass r e) (Icc a 1) := by
    intro r hr
    have h1 := p.fp hr.2
    have h2 : 0 < 2-r := by linarith [hr.2]
    apply ContinuousAt.continuousWithinAt
    unfold mass X Y Z F
    unfold F at h1
    fun_prop (disch := positivity)
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc ha1.le cont
    (show p.mass 1 0 ∈ Icc (p.mass a e) (p.mass 1 e) from ⟨le.le,ge⟩)
  refine ⟨r,ap.trans_le hr.1,hr.2,eq,near (y := (r,e)) ?_⟩
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, sub_zero, abs_of_pos he, max_lt_iff, abs_lt]
  exact ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,ed⟩

end CyclicDualPhos.Q5.Physical.Scarce.Params
