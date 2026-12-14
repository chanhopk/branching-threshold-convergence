module
public import CyclicDualPhos.Q5Separation
public import Mathlib.Analysis.ODE.Gronwall
public import CyclicDualPhos.Q5Global
public import CyclicDualPhos.Q5Limit

/-! Control both signs of time for the auxiliary field. Pull nearby
states back within the fixed-total affine space, without requiring
backward invariance of the nonnegative simplex. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Set Fraction Filter Topology
open scoped NNReal
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ≥0}
    {V : E → E} {f : E → ℝ → E}

theorem shift_time (lip : LipschitzWith k V) (init : ∀ x, f x 0 = x)
    (der : ∀ x t, HasDerivAt (f x) (V (f x t)) t) (x : E) (t u : ℝ) :
    f (f x t) u = f x (t + u) := by
  have dh (s : ℝ) : HasDerivAt (fun r => f x (t+r)) (V (f x (t+s))) s := by
    have h := (der x (t+s)).scomp s ((hasDerivAt_const s t).fun_add (hasDerivAt_id' s))
    simpa [Function.comp_def] using h
  have eq : f (f x t) = fun r => f x (t+r) :=
    ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (t₀ := 0)
      (fun _ => lip.lipschitzOnWith) (fun s => ⟨der _ s,mem_univ _⟩)
      (fun s => ⟨dh s,mem_univ _⟩) (by simp [init])
  exact congrFun eq u

theorem initial_cont (lip : LipschitzWith k V) (init : ∀ x, f x 0 = x)
    (der : ∀ x t, HasDerivAt (f x) (V (f x t)) t) (t : ℝ) :
    Continuous (fun x => f x t) := by
  let g := fun x u => f x (t*u)
  let A := fun x => t • V x
  let L := ‖t‖₊ * k
  have hl : LipschitzWith L A := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    unfold A
    rw [dist_eq_norm, ← smul_sub,norm_smul, ← dist_eq_norm]
    have hi := mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) (norm_nonneg t)
    simpa [L,mul_assoc] using hi
  have dg (x : E) (s : ℝ) : HasDerivAt (g x) (A (g x s)) s := by
    have h := (der x (t*s)).scomp s ((hasDerivAt_id' s).const_mul t)
    simpa [A,g,Function.comp_def] using h
  have cg (x : E) : Continuous (g x) :=
    continuous_iff_continuousAt.mpr fun s => (dg x s).continuousAt
  have h : LipschitzWith (Real.exp L).toNNReal (fun x => f x t) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have b := dist_le_of_trajectories_ODE (v := fun _ => A) (a := 0) (b := 1)
      (δ := dist x y) (fun _ => hl) (cg x).continuousOn
      (fun s _ => (dg x s).hasDerivWithinAt) (cg y).continuousOn
      (fun s _ => (dg y s).hasDerivWithinAt) (by simp [g,init]) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [g,Real.coe_toNNReal _ (Real.exp_pos _).le,mul_comm] using b
  exact h.continuous

omit [NormedSpace ℝ E] in
theorem uniform_patch {K : Set E} (compact : IsCompact K)
    (c : ∀ t, Continuous (fun x => f x t))
    {z : E} (conv : ∀ x ∈ K, Tendsto (f x) atTop (𝓝 z))
    (U : Set E) (op : IsOpen U) (ne : ∃ x ∈ K, x ∈ U)
    {r : ℝ} (hr : 0 < r) :
    ∃ (x : E) (n : ℕ) (δ : ℝ), x ∈ K ∧ x ∈ U ∧ 0 < δ ∧
      ∀ y ∈ K, dist y x < δ → ∀ t ≥ (n:ℝ), dist (f y t) z ≤ r := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let D : ℕ → Set K := fun n => ⋂ t : ℝ, ⋂ (_ : (n:ℝ) ≤ t),
      {x : K | dist (f x t) z ≤ r}
  have closed (n) : IsClosed (D n) := isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (((c t).comp continuous_subtype_val).dist continuous_const) continuous_const
  have cover : ⋃ n, D n = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨t,ht⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (conv x x.property) r hr)
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun u => mem_iInter.mpr fun hu =>
      (ht u (hn.trans hu)).le⟩
  have dense := dense_iUnion_interior_of_closed closed cover
  obtain ⟨a,ha,ha'⟩ := ne
  obtain ⟨x,hx,hx'⟩ := dense_iff_inter_open.mp dense (Subtype.val ⁻¹' U)
    (op.preimage continuous_subtype_val) ⟨⟨a,ha⟩,ha'⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hn)
  refine ⟨x,n,δ,x.property,hx,hδ,?_⟩
  intro y hy hxy t ht
  have inside : (⟨y,hy⟩ : K) ∈ D n := ball hxy
  exact mem_iInter.mp (mem_iInter.mp inside t) ht
end

variable {ι : Type} [Fintype ι] {C : ι → Chemistry} {S : ℝ}

def plane (C : ι → Chemistry) (S : ℝ) (a : State ι) : Prop :=
  (∀ i, (C i).pair = false → (a i).2 = 0) ∧
    (∑ i, ((a i).1 + (a i).2)) = S

theorem plane_shift {z v : State ι} (hz : z ∈ simplex C S)
    (mass : (∑ i, ((v i).1 + (v i).2)) = 0)
    (padded : ∀ i, (C i).pair = false → (v i).2 = 0) (c : ℝ) :
    plane C S (z + c • v) := by
  constructor
  · intro i hi
    change (z i).2 + c * (v i).2 = 0
    rw [(hz.1 i).2.2 hi,padded i hi,mul_zero,add_zero]
  · have h : (∑ i, ((z i).1 + (z i).2)) + c * ∑ i, ((v i).1 + (v i).2) = S := by
      rw [hz.2,mass,mul_zero,add_zero]
    rw [Finset.mul_sum,← Finset.sum_add_distrib] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    change (z i).1 + c*(v i).1 + ((z i).2 + c*(v i).2) = _
    ring

theorem open_interior {α : Type} [Finite α] (C : α → Chemistry) :
    IsOpen {x | interiorState C x} := by
  unfold interiorState
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have p : Continuous (fun a : State α => a i) := continuous_apply i
  rw [Set.ofPred_and]
  apply IsOpen.inter (isOpen_lt continuous_const p.fst)
  by_cases e : (C i).pair = true
  · simpa [e] using isOpen_lt (continuous_const (y := (0:ℝ))) p.snd
  · simp [e]

theorem in_class {z : State ι} (hz : plane C S z) (pos : interiorState C z) :
    z ∈ simplex C S := by
  refine ⟨fun i => ⟨(pos i).1.le,?_,hz.1 i⟩,hz.2⟩
  cases h : (C i).pair with
  | false => exact (hz.1 i h).ge
  | true => exact ((pos i).2 h).le

theorem no_attractor [Nonempty ι] (hs : 0 < S)
    {z v : State ι} (hz : z ∈ simplex C S) (int : interiorState C z) (nv : v ≠ 0)
    (mass : (∑ i, ((v i).1 + (v i).2)) = 0)
    (padded : ∀ i, (C i).pair = false → (v i).2 = 0)
    {W : State ι → State ι} (hW : ContDiff ℝ 1 W) {s : ℝ}
    (sp : 0 < s) (eig : fderiv ℝ W z v = s • v)
    (f : State ι → ℝ → State ι)
    (hc : ∀ t, Continuous (fun x => f x t))
    (inv : ∀ x t, f (f x t) (-t) = x)
    (pres : ∀ x, plane C S x → ∀ t, plane C S (f x t))
    (stays : ∀ x ∈ simplex C S, ∀ t ≥ 0, f x t ∈ simplex C S)
    (der : ∀ x ∈ simplex C S, ∀ t ≥ 0, HasDerivAt (f x) (W (f x t)) t) :
    ∃ x ∈ simplex C S, ¬ Tendsto (f x) atTop (𝓝 z) := by
  obtain ⟨Q,a,ha,hv,form⟩ := shift_form _ (gram ι) gram_lower nv sp eig
  obtain ⟨r,hr,sep⟩ := local_sep (hW.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero) Q a form
  by_contra! all
  obtain ⟨x,n,δ,hx,hxi,hδ,patch⟩ := uniform_patch (simplex_compact C hs.le) hc all
    _ (open_interior C) ⟨z,hz,int⟩ hr
  let t : ℝ := n
  have ht : 0 ≤ t := by unfold t; positivity
  let pull := fun c : ℝ => f (f x t + c • v) (-t)
  have cont : Continuous pull :=
    (hc (-t)).comp (continuous_const.add (continuous_id.smul continuous_const))
  have init : pull 0 = x := by simp [pull,inv]
  have near : ∀ᶠ c in 𝓝[>] (0:ℝ), interiorState C (pull c) ∧ dist (pull c) x < δ := by
    have lim : Tendsto pull (𝓝[>] (0:ℝ)) (𝓝 x) :=
      by simpa only [init] using (cont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact (lim.eventually ((open_interior C).mem_nhds hxi)).and
      (lim.eventually (Metric.ball_mem_nhds _ hδ))
  obtain ⟨c,cp,inter,dist'⟩ :=
    ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and near).exists
  let y := pull c
  have hy : y ∈ simplex C S :=
    in_class (pres _ (plane_shift (stays x hx t ht) mass padded c) (-t)) inter
  have back : f y t - f x t = c • v := by
    have h := inv (f x t + c • v) (-t)
    rw [neg_neg] at h
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))
  have here : dist x x < δ := by simpa using hδ
  have impossible := no_two ha sep
    (t := t) (f := f y) (g := f x)
    (fun u h => der y hy u (ht.trans h)) (fun u h => der x hx u (ht.trans h))
    (patch y hy dist') (patch x hx here) (all y hy) (all x hx)
  simp only [back,map_smul,smul_apply,smul_eq_mul] at impossible
  exact (show 0 < c * (c * Q v v) by positivity).not_ge impossible

end CyclicDualPhos.Q5.Physical
