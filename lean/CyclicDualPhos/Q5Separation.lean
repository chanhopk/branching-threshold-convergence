module
public import CyclicDualPhos.Q5ModeModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A shifted bilinear equation provides a local separating function
for differences of trajectories. No diagonalization of the time map. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Set
variable {ι : Type} [Fintype ι]

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def gram (ι : Type) [Fintype ι] : Form (State ι) :=
  ∑ i : ι,
    let π : State ι →L[ℝ] ℝ × ℝ := ContinuousLinearMap.proj i
    let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp π
    let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp π
    a.smulRight a + b.smulRight b

theorem gram_lower (z : State ι) : ‖z‖^2 ≤ gram ι z z := by
  have val : gram ι z z = ∑ i, ((z i).1^2 + (z i).2^2) := by
    unfold gram
    rw [sum_apply,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (z i).1 * (z i).1 + (z i).2 * (z i).2 = _
    ring
  rw [val]
  let R := ∑ i, ((z i).1^2 + (z i).2^2)
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  apply (Real.le_sqrt (norm_nonneg z) hr).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
  intro i
  have h : (z i).1^2 + (z i).2^2 ≤ R :=
    Finset.single_le_sum (f := fun j => (z j).1^2 + (z j).2^2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  rw [Prod.norm_def]
  apply max_le
  · apply (Real.le_sqrt (norm_nonneg _) hr).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  · apply (Real.le_sqrt (norm_nonneg _) hr).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def op (A : E →L[ℝ] E) : Module.End ℝ (Form E) where
  toFun Q := Q.comp A + (Q.flip.comp A).flip
  map_add' := by
    intro Q R
    ext x y
    change Q (A x) y + R (A x) y + (Q x (A y) + R x (A y)) = _
    simp [add_comm,add_left_comm]
  map_smul' := by
    intro a Q
    ext x y
    change a * Q (A x) y + a * Q x (A y) = a * (Q (A x) y + Q x (A y))
    ring

theorem shift_form [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (B : Form E) (lower : ∀ x, ‖x‖ ^ 2 ≤ B x x)
    {v : E} (nv : v ≠ 0) {s : ℝ} (hs : 0 < s) (mode : A v = s • v) :
    ∃ (Q : Form E) (a : ℝ), 0 < a ∧ 0 < Q v v ∧
      ∀ x : E, a * Q x x + ‖x‖ ^ 2 ≤ Q (A x) x + Q x (A x) := by
  obtain ⟨a,ha,good⟩ := (Ioo_infinite (show 0 < 2*s by positivity)).exists_notMem_finite
    (Module.End.finite_spectrum (op A))
  have bij := (Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp good)
  obtain ⟨Q,h⟩ := bij.2 (-B)
  have eq (x : E) : a * Q x x - (Q (A x) x + Q x (A x)) = -B x x := by
    exact congrArg (fun R : Form E => R x x) h
  refine ⟨Q,a,ha.1,?_,fun x => by linarith only [eq x,lower x]⟩
  have g := eq v
  rw [mode,map_smul,smul_apply,map_smul,smul_eq_mul] at g
  by_contra! neg
  have hv : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr nv) 2
  linarith only [g,hv,lower v,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2.le) neg]


theorem local_sep {W : E → E} {A : E →L[ℝ] E} {z : E}
    (hd : HasStrictFDerivAt W A z) (Q : Form E) (a : ℝ)
    (bound : ∀ x, a * Q x x + ‖x‖ ^ 2 ≤ Q (A x) x + Q x (A x)) :
    ∃ r > 0, ∀ x y, dist x z ≤ r → dist y z ≤ r →
      a * Q (x - y) (x - y) ≤ Q (W x - W y) (x - y) + Q (x - y) (W x - W y) := by
  let ε := 1 / (2*(‖Q‖+1))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨d,hpos,close⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def ep)
  refine ⟨d/2,half_pos hpos,?_⟩
  intro x y hx hy
  have near : dist (x,y) (z,z) < d := by
    rw [Prod.dist_eq]
    exact max_lt (hx.trans_lt (half_lt_self hpos)) (hy.trans_lt (half_lt_self hpos))
  let v := x-y
  let u := W x-W y
  have err : ‖u - A v‖ ≤ ε * ‖v‖ := close near
  have main : ‖Q‖ * ‖u - A v‖ * ‖v‖ ≤ ‖v‖^2 / 2 := by
    calc
      _ ≤ (‖Q‖ + 1) * (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one) err
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by unfold ε; field_simp
  have aux (b c : E) : Q b c ≤ ‖Q‖ * ‖b‖ * ‖c‖ :=
    (le_abs_self _).trans (((Q b).le_opNorm c).trans
      (mul_le_mul_of_nonneg_right (Q.le_opNorm b) (norm_nonneg _)))
  have h1 := aux (A v-u) v
  have h2 := aux v (A v-u)
  rw [norm_sub_rev (A v) u,map_sub Q (A v) u,sub_apply] at h1
  rw [norm_sub_rev (A v) u,map_sub (Q v) (A v) u] at h2
  change a * Q v v ≤ Q u v + Q v u
  linarith only [h1,h2,main,bound v]

theorem no_two {W : E → E} {z : E} {Q : Form E} {a r : ℝ} (ha : 0 < a)
    (sep : ∀ x y, dist x z ≤ r → dist y z ≤ r →
      a * Q (x - y) (x - y) ≤ Q (W x - W y) (x - y) + Q (x - y) (W x - W y))
    {f g : ℝ → E} {t : ℝ}
    (df : ∀ s ≥ t, HasDerivAt f (W (f s)) s)
    (dg : ∀ s ≥ t, HasDerivAt g (W (g s)) s)
    (hf : ∀ s ≥ t, dist (f s) z ≤ r)
    (hg : ∀ s ≥ t, dist (g s) z ≤ r)
    (cf : Tendsto f atTop (𝓝 z)) (cg : Tendsto g atTop (𝓝 z)) :
    Q (f t - g t) (f t - g t) ≤ 0 := by
  let u := fun s => f s - g s
  let v := fun s => W (f s) - W (g s)
  let m := fun s => Q (u s) (u s)
  let b := fun s => Q (v s) (u s) + Q (u s) (v s)
  have dm (s) (hs : t ≤ s) : HasDerivAt m (b s) s := by
    have hu : HasDerivAt u (v s) s := (df s hs).fun_sub (dg s hs)
    exact (Q.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hu
  have der (s) (hs : t ≤ s) :
      HasDerivAt (fun w => Real.exp (-a*w) * m w)
        (Real.exp (-a*s) * (b s-a*m s)) s := by
    have h := (Real.hasDerivAt_exp (-a*s)).comp s ((hasDerivAt_id' s).const_mul (-a))
    apply (h.fun_mul (dm s hs)).congr_deriv
    simp only [Function.comp_apply]
    ring
  have mono : MonotoneOn (fun s => Real.exp (-a*s)*m s) (Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s hs => (der s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (der s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h : t ≤ s := interior_subset hs
      rw [(der s h).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (sep _ _ (hf s h) (hg s h)))
  have lim : Tendsto u atTop (𝓝 0) := by simpa [u] using cf.sub cg
  have cm : Tendsto m atTop (𝓝 0) := by
    have h : Continuous (fun x : E => Q x x) := Q.continuous.clm_apply continuous_id
    simpa [m,Function.comp_def] using (h.tendsto 0).comp lim
  by_contra! h
  obtain ⟨s,hst,small⟩ := ((eventually_ge_atTop t).and
    (cm.eventually (gt_mem_nhds (show 0 < m t from h)))).exists
  have lt : Real.exp (-a*s)*m s < Real.exp (-a*t)*m t :=
    (mul_lt_mul_of_pos_left small (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr ha.le))) h.le)
  exact lt.not_ge (mono le_rfl hst hst)

end

end CyclicDualPhos.Q5.Physical
