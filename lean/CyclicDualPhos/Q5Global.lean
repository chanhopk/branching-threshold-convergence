module
public import CyclicDualPhos.Q5PhysicalModel
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Picard solutions of the clipped vector field and positivity. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction Set Filter Topology Metric
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → E} {K : ℝ≥0}

theorem global_path [CompleteSpace E] (lip : LipschitzWith K V)
    (M : ℝ≥0) (bounded : ∀ x, ‖V x‖ ≤ M) (z : E) :
    ∃ f : ℝ → E, f 0 = z ∧ ∀ t, HasDerivAt f (V (f t)) t := by
  have piece (a : ℝ≥0) : ∃ f : ℝ → E, f 0 = z ∧
      ∀ t ∈ Ioo (- (a:ℝ)) (a:ℝ), HasDerivAt f (V (f t)) t := by
    let t₀ : Icc (- (a:ℝ)) (a:ℝ) := ⟨0,by simp⟩
    have h : IsPicardLindelof (fun _ => V) t₀ z (M*a) 0 M K := by
      refine ⟨fun _ _ => lip.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => bounded x, ?_⟩
      simp [t₀]
    obtain ⟨f,e,hf⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f,e,fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose f f0 hf using piece
  have agree (a b : ℝ≥0) (t : ℝ) (ha : |t| < a) (hb : |t| < b) : f a t = f b t := by
    have hm := lt_min ha hb
    have hpos := (abs_nonneg t).trans_lt hm
    have h1 : Ioo (-(min (a:ℝ) (b:ℝ))) (min (a:ℝ) (b:ℝ)) ⊆ Ioo (-(a:ℝ)) a :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have h2 : Ioo (-(min (a:ℝ) (b:ℝ))) (min (a:ℝ) (b:ℝ)) ⊆ Ioo (-(b:ℝ)) b :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
      (f := f a) (g := f b) (t₀ := 0) (fun _ _ => lip.lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-(min (a:ℝ) (b:ℝ))) (min (a:ℝ) (b:ℝ))
        from ⟨neg_lt_zero.mpr hpos,hpos⟩)
      (fun u hu => ⟨hf a u (h1 hu),mem_univ _⟩)
      (fun u hu => ⟨hf b u (h2 hu),mem_univ _⟩)
      ((f0 a).trans (f0 b).symm) (abs_lt.mp hm)
  let n := fun t : ℝ => (⟨|t| + 1, by positivity⟩ : ℝ≥0)
  have big (t : ℝ) : |t| < n t := lt_add_one _
  refine ⟨fun t => f (n t) t,f0 _,fun t => ?_⟩
  apply (hf (n t) t (abs_lt.mp (big t))).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (big t))] with u hu
  exact agree (n u) (n t) u (big u) hu

theorem forward_unique (lip : LipschitzWith K V) {f g : ℝ → E}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (V (f t)) (Ici 0) t)
    (hg : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (V (g t)) (Ici 0) t)
    (start : f 0 = g 0) : EqOn f g (Ici 0) := by
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ)
    (a := 0) (b := t) (f := f) (g := g) (fun _ _ => lip.lipschitzOnWith)
    (fun u hu => (hf u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ => mem_univ _) (fun u hu => (hg u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hg u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ => mem_univ _) start (right_mem_Icc.mpr ht)

theorem barrier {f g : ℝ → ℝ} (d : ∀ s, HasDerivAt f (g s) s)
    (h0 : 0 ≤ f 0) (inward : ∀ s, f s ≤ 0 → 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  by_contra! neg
  have cf := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  obtain ⟨a,ha,ma⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const cf)).exists_isMaxOn
    (s := Icc 0 t ∩ {u | 0 ≤ f u}) ⟨0,⟨le_rfl,ht⟩,h0⟩ continuous_id.continuousOn
  have hmono : MonotoneOn f (Icc a t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cf.continuousOn
      (fun u _ => (d u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(d u).deriv]
    apply inward
    by_contra! pos
    exact hu.1.not_ge (ma (show u ∈ Icc 0 t ∩ {w | 0 ≤ f w} from
      ⟨⟨ha.1.1.trans hu.1.le,hu.2.le⟩,pos.le⟩))
  exact neg.not_ge (le_trans ha.2 (hmono (left_mem_Icc.mpr ha.1.2)
    (right_mem_Icc.mpr ha.1.2) ha.1.2))


variable {ι : Type} [Fintype ι] {S : ℝ} {C : ι → Chemistry}

def chop (S x : ℝ) := max 0 (min x S)
def clip (S : ℝ) (z : State ι) : State ι :=
  fun i => (chop S (z i).1, chop S (z i).2)

theorem clip_lip : LipschitzWith 1 (clip (ι := ι) S) := by
  have h : LipschitzWith 1 (chop S) := by
    have h0 : LipschitzWith 0 (fun _ : ℝ => (0:ℝ)) := LipschitzWith.const _
    have h1 : LipschitzWith 0 (fun _ : ℝ => S) := LipschitzWith.const _
    unfold chop; simpa using h0.max (LipschitzWith.id.min h1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have b (u v : ℝ) : dist (chop S u) (chop S v) ≤ dist u v := by simpa using h.dist_le_mul u v
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le_max (b _ _) (b _ _)

theorem clip_nonneg (S : ℝ) (x : ℝ) : 0 ≤ chop S x := le_max_left _ _
theorem clip_zero {x : ℝ} (S : ℝ) (h : x ≤ 0) : chop S x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

theorem clip_ball (hs : 0 ≤ S) (z : State ι) : clip S z ∈ closedBall 0 S := by
  have aux (x : ℝ) : ‖chop S x‖ ≤ S := by
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_nonneg S x)]
    exact max_le hs (min_le_right _ _)
  rw [mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hs).mpr fun i =>
    (show max ‖chop S (z i).1‖ ‖chop S (z i).2‖ ≤ S from max_le (aux _) (aux _))

theorem clip_eq {z : State ι} (h : z ∈ simplex C S) : clip S z = z := by
  funext i
  have tot : (z i).1 + (z i).2 ≤ S := by
    rw [← h.2]
    exact Finset.single_le_sum (f := fun j => (z j).1 + (z j).2)
      (fun j _ => add_nonneg (h.1 j).1 (h.1 j).2.1) (Finset.mem_univ i)
  have x := (h.1 i).1
  have y := (h.1 i).2.1
  simp [clip,chop,min_eq_left (by linarith : (z i).1 ≤ S),
    min_eq_left (by linarith : (z i).2 ≤ S),max_eq_right x,max_eq_right y]

theorem simplex_compact (C : ι → Chemistry) (hs : 0 ≤ S) : IsCompact (simplex C S) := by
  apply (isCompact_closedBall (0 : State ι) S).of_isClosed_subset
  · have hc : Continuous (fun z : State ι => ∑ i, ((z i).1 + (z i).2)) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).fst.add (continuous_apply i).snd
    refine IsClosed.inter (s₁ := {z : State ι | ∀ i, 0 ≤ (z i).1 ∧ 0 ≤ (z i).2 ∧
      ((C i).pair = false → (z i).2 = 0)}) ?_ (isClosed_eq hc (continuous_const (y := S)))
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    have ca : Continuous (fun z : State ι => z i) := continuous_apply i
    simp only [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const ca.fst) ?_
    refine IsClosed.inter (isClosed_le continuous_const ca.snd) ?_
    by_cases h : (C i).pair = false
    · simpa [h] using (isClosed_eq ca.snd (continuous_const (y := (0:ℝ))))
    · simp [h]
  · intro z hz
    exact (clip_eq hz) ▸ clip_ball hs z

theorem simplex_nonempty [Nonempty ι] (C : ι → Chemistry) (hs : 0 ≤ S) :
    (simplex C S).Nonempty := by
  classical
  let j : ι := Classical.arbitrary ι
  refine ⟨fun i => (if i = j then S else 0,0),fun i => ?_,?_⟩
  · simp; split <;> simp [hs]
  · simp

theorem clamped (hs : 0 ≤ S) {W : State ι → State ι} (hw : ContDiff ℝ 1 W) :
    ∃ K M : ℝ≥0, LipschitzWith K (W ∘ clip S) ∧ ∀ z, ‖(W ∘ clip S) z‖ ≤ M := by
  have compact := isCompact_closedBall (0 : State ι) S
  obtain ⟨k,hk⟩ := compact.exists_bound_of_continuousOn
    (hw.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨l,hl⟩ := compact.exists_bound_of_continuousOn hw.continuous.continuousOn
  have lip : LipschitzOnWith k.toNNReal W (closedBall (0 : State ι) S) := by
    apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hw.differentiable one_ne_zero x) _ (convex_closedBall _ _)
    intro x hx
    exact_mod_cast (show ‖fderiv ℝ W x‖ ≤ (k.toNNReal:ℝ) from
      (hk x hx).trans (Real.le_coe_toNNReal k))
  refine ⟨k.toNNReal,l.toNNReal,?_,fun z => (hl _ (clip_ball hs z)).trans (Real.le_coe_toNNReal l)⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  have h : dist (clip S z) (clip S w) ≤ dist z w := by
    simpa using (clip_lip (S := S)).dist_le_mul z w
  exact (lip.dist_le_mul _ (clip_ball hs z) _ (clip_ball hs w)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

end CyclicDualPhos.Q5.Physical
