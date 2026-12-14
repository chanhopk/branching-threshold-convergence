module
public import CyclicDualPhos.Q5BypassModel

/-! An expanding mode for each strict violation. We solve one real
residual by continuity at inverse load zero, then at a finite load. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Fraction
open Set Filter Topology

def second (q d x s : ℝ) := (q * x - s) / (d * x + s * (2 * x + 1))

/-- Division by a fixed quantity possibly zero is harmless here.
At q = 1 the numerator in helper is zero and the site is omitted. -/
def scale (q d x : ℝ) := 1 + 2 * q * x / ((1 - q) * d)

def helper (q d x s : ℝ) := (1 - q) / (1 + s * scale q d x)

def shift (q d x s : ℝ) := 1 + x^2 + (d * x / q) * (1 + second q d x s)

def residual (q d x s : ℝ) :=
  s * shift q d x s + 1 + d * second q d x s - helper q d x s

theorem right_negative {f : ℝ → ℝ} (hc : ContinuousAt f 0) (hn : f 0 < 0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < 0 :=
  (hc.eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds

theorem small_rate {q d : ℝ} (bad : q < d) :
    ∃ s : ℝ, 0 < s ∧ residual q d 0 s < 0 := by
  let g := fun s : ℝ => s + 1 - d - (1 - q) / (1 + s)
  have h : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := norm_num)
  have gn : g 0 < 0 := by simp [g]; linarith
  obtain ⟨s,hs,sg⟩ :=
    ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
      (right_negative h gn)).exists
  have sp : 0 < s := hs
  refine ⟨s,sp,?_⟩
  have eq : second q d 0 s = -1 := by simp [second,sp.ne']
  simpa [residual,shift,helper,scale,eq,g,sub_eq_add_neg] using sg

theorem finite_load {q d : ℝ} (bad : q < d) (lower : ℝ) :
    ∃ x s : ℝ, 0 < x ∧ lower < 1 / x ∧ 0 < s ∧ residual q d x s < 0 := by
  obtain ⟨s,hs,hn⟩ := small_rate bad
  have h : ContinuousAt (fun x => residual q d x s) 0 := by
    have a : ContinuousAt (fun x => second q d x s) 0 := by
      unfold second
      exact (by fun_prop : ContinuousAt (fun x : ℝ => q * x - s) 0).div
        (by fun_prop) (by simpa using hs.ne')
    have b : ContinuousAt (fun x => scale q d x) 0 := by
      unfold scale
      exact continuousAt_const.add ((by fun_prop : ContinuousAt (fun x : ℝ => 2*q*x) 0).div_const _)
    have c : ContinuousAt (fun x => helper q d x s) 0 := by
      exact continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul b))
        (by simp [scale]; linarith)
    have e : ContinuousAt (fun x => shift q d x s) 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).add
        (((continuousAt_const.mul continuousAt_id).div_const q).mul (continuousAt_const.add a))
    exact (((continuousAt_const.mul e).add continuousAt_const).add (continuousAt_const.mul a)).sub c
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), lower*x < 1 := by
    have t : ContinuousAt (fun x : ℝ => lower * x) 0 := by fun_prop
    exact (t.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hl,hr⟩ :=
    ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
      (small.and (right_negative h hn))).exists
  exact ⟨x,s,hx,(lt_div_iff₀ hx).mpr hl,hs,hr⟩


theorem root {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) (lower : ℝ) :
    ∃ x s : ℝ, 0 < x ∧ lower < 1 / x ∧ 0 < s ∧ residual q d x s = 0 := by
  obtain ⟨x,b,hx,hL,hb,hn⟩ := finite_load bad lower
  have hd := hq.trans bad
  have scale_pos : 0 < scale q d x :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu) hd.le))
  have hc : ContinuousOn (residual q d x) (Icc 0 b) := by
    apply ContinuousOn.congr (f := fun s => residual q d x s) _ (fun _ _ => rfl)
    intro s hs
    have h0 : 0 ≤ s := hs.1
    apply ContinuousAt.continuousWithinAt
    unfold residual shift second helper
    fun_prop (disch := positivity)
  have rz : residual q d x 0 = 2*q := by
    simp only [residual,zero_mul,zero_add,second,sub_zero,helper]
    field_simp
    ring
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' hb.le hc
    (show (0:ℝ) ∈ Icc (residual q d x b) (residual q d x 0) from ⟨hn.le,by linarith⟩)
  refine ⟨x,s,hx,hL,lt_of_le_of_ne hs.1 ?_,hz⟩
  intro e
  rw [← e] at hz
  linarith

theorem bypass_growth {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d)
    (lower : ℝ) :
    ∃ k J L H X Y Z : ℝ, lower < L ∧
      Steady q d k J L H X Y Z ∧ Growing q d k J L H X Y Z := by
  obtain ⟨x,s,hx,hL,hs,eq⟩ := root hq hu bad lower
  have hd := hq.trans bad
  let k := x^2
  let J := d / (q*x)
  let L := 1 / x
  let H := (1-q)*J
  let Z := if q = 1 then 0 else H+1
  let b := second q d x s
  let c := helper q d x s
  have hk : 0 < k := by unfold k; positivity
  have hj : 0 < J := by unfold J; positivity
  have hl : 0 < L := by unfold L; positivity
  have bj : q*J = d*L := by unfold J L; field_simp
  have kj : k*J = d*x/q := by unfold k J; field_simp
  refine ⟨k,J,L,H,J+k*J,L+L,Z,hL,?_,?_⟩
  · refine ⟨hk,hj,hl,lt_add_of_pos_right _ (mul_pos hk hj),lt_add_of_pos_right _ hl,
      by ring,by ring,?_,sub_eq_zero.mpr bj,sub_self _,?_⟩
    · unfold H
      linarith
    · rcases hu.eq_or_lt with h | h
      · left; simp [Z,H,h]
      · have hh : 0 < H := mul_pos (sub_pos.mpr h) hj
        right
        simp [Z,h.ne,hh,h]
  · have den : 0 < d*x+s*(2*x+1) := by positivity
    have pos : 0 < 1+b := by
      unfold b second
      rw [add_comm, ← neg_lt_iff_pos_add,lt_div_iff₀ den]
      nlinarith [mul_pos hx hd,mul_pos hx hq,mul_pos hx hs]
    have sh : 0 < shift q d x s := by
      change 0 < 1 + x^2 + (d*x/q)*(1+b)
      positivity
    refine ⟨s,b,c,shift q d x s,b+b+L*(1+b),scale q d x*c,hs,sh,?_,?_,?_,?_,?_⟩
    · rw [add_sub_cancel_left,kj]
      unfold shift b k
      ring
    · ring
    · change s * shift q d x s + 1 + d * b - c = 0 at eq
      linarith
    · unfold L b second
      field_simp
      ring
    · rcases hu.eq_or_lt with h | h
      · left; simp [c,helper,h]
      · have hh : 0 < H := mul_pos (sub_pos.mpr h) hj
        have hscl : scale q d x = 1 + 2/H := by
          unfold scale H J
          have hp : 0 < 1-q := sub_pos.mpr h
          field_simp
        refine Or.inr ⟨h,?_,?_⟩
        · rw [hscl,show Z = H+1 from by simp [Z,h.ne]]
          field_simp
          ring
        · have hp : 0 < scale q d x := by rw [hscl]; positivity
          have he : c * (1 + s*scale q d x) = 1-q :=
            div_mul_cancel₀ _ (by positivity : 1 + s*scale q d x ≠ 0)
          linarith

end CyclicDualPhos.Q5.Fraction
