module
public import CyclicDualPhos.Q5Free
public import CyclicDualPhos.Q5Global
public import CyclicDualPhos.Q5Load

/-! From fixed chemistry and routing to the normalized energy hypotheses. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Set Fraction Filter Topology
open scoped NNReal

variable {ι : Type} [Fintype ι] {S : ℝ} {C : ι → Chemistry} {R : Routing ι}

def laws (R : Routing ι) (C : ι → Chemistry) (i : ι) :=
  law (C i) ((C i).c₁ / R.p i) ((C i).c₂ / R.retained i)

def wall (C : ι → Chemistry) (S : ℝ) := ∑ i, S / (C i).J

theorem wall_nn (C : ι → Chemistry) (hs : 0 < S) : 0 ≤ wall C S :=
  Finset.sum_nonneg fun i _ => (div_pos hs (C i).hj).le

theorem realize (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1) :
    Realized R (laws R C) C S (wall C S) (simplex C S) := by
  intro z hz
  refine ⟨hz.2, fun i => ?_⟩
  obtain ⟨hx,hy,zero⟩ := hz.1 i
  have a := div_pos (C i).first (R.hp i)
  have b : 0 < (C i).c₂ / R.retained i :=
    div_pos (C i).second (mul_pos (R.hq i) (R.hp i))
  refine ⟨hx,hy,?_⟩
  split
  · rename_i pair
    have h := anchor_eq (C i) a b hy
    have sy : (z i).2 ≤ S := by
      rw [← hz.2]
      exact (le_add_of_nonneg_left hx).trans
        (Finset.single_le_sum (f := fun j => (z j).1 + (z j).2)
          (fun j _ => add_nonneg (hz.1 j).1 (hz.1 j).2.1) (Finset.mem_univ i))
    refine ⟨?_,h.1,?_,fun u v => enzyme (C i) (u,v), fun u hu =>
      pair_site (C i) pair ((le_min h.1 hx).trans hu.1) hy⟩
    · change first (C i) _ _ = last (C i) _ _ _
      simp only [last,pair,ite_true,first]; exact h.2
    · exact (div_le_div_of_nonneg_right sy (C i).hj.le).trans
        (Finset.single_le_sum (f := fun j => S / (C j).J)
          (fun j _ => (div_pos hs (C j).hj).le) (Finset.mem_univ i))
  · rename_i single
    have eq := zero (Bool.eq_false_iff.mpr single)
    refine ⟨sing i (Bool.eq_false_iff.mpr single),eq,?_,enzyme (C i) (z i),
      (enzyme_spec (C i) (z i)).1,?_,rfl⟩
    · change first (C i) _ _ = last (C i) _ _ _
      simp [last,single]
    · have h := physical_bal (C i) hx hy
      dsimp only at h
      rw [show bound (C i).J (z i).2 (enzyme (C i) ((z i).1,(z i).2)) = 0
          by rw [eq]; simp [bound],add_zero] at h
      exact h

def drift (R : Routing ι) (C : ι → Chemistry) (z : State ι) : State ι :=
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  fun i => (R.input r o i - R.p i * r i, R.retained i * (r i - o i))

theorem drift_smooth (R : Routing ι) (C : ι → Chemistry) :
    ContDiff ℝ 1 (drift R C) := by
  have hf (i : ι) : ContDiff ℝ 1 (fun z => firstFlux (laws R C) z i) :=
    (first_smooth (C i) _).comp (contDiff_apply ℝ (fun _ : ι => ℝ × ℝ) i)
  have hg (i : ι) : ContDiff ℝ 1 (fun z => lastFlux (laws R C) z i) :=
    (last_smooth (C i) _ _).comp (contDiff_apply ℝ (fun _ : ι => ℝ × ℝ) i)
  apply contDiff_pi.mpr
  intro i
  exact ((ContDiff.sum (fun j _ => (contDiff_const.mul (hf j)).add
    (contDiff_const.mul (hg j)))).sub (contDiff_const.mul (hf i))).prodMk
      (contDiff_const.mul ((hf i).sub (hg i)))

theorem conserved (R : Routing ι) (C : ι → Chemistry) (z : State ι) :
    (∑ i, ((drift R C z i).1 + (drift R C z i).2)) = 0 := by
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  have h : ∑ i, R.input r o i =
      ∑ j, ((1-R.q j) * R.p j * r j + R.retained j * o j) := by
    unfold Routing.input
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,R.split,R.term,Routing.retained]
  change (∑ i, (R.input r o i - R.p i * r i + R.retained i * (r i - o i))) = 0
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  unfold Routing.retained
  ring


theorem positive_bound {k x e : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (he : 0 < e) :
    0 ≤ bound k x e := by unfold bound; positivity

theorem inward (R : Routing ι) (C : ι → Chemistry)
    (S : ℝ) (z : State ι) (i : ι) :
    let d := drift R C (clip S z) i
    ((z i).1 ≤ 0 → 0 ≤ d.1) ∧ ((z i).2 ≤ 0 → 0 ≤ d.2) ∧
    ((C i).pair = false → d.2 = 0) := by
  let r := firstFlux (laws R C) (clip S z)
  let o := lastFlux (laws R C) (clip S z)
  have hr (j : ι) : 0 ≤ r j :=
    mul_nonneg (div_pos (C j).first (R.hp j)).le
      (positive_bound (C j).hk (clip_nonneg _ _) (enzyme_spec _ _).1)
  have ho (j : ι) : 0 ≤ o j := by
    change 0 ≤ last (C j) _ _ _
    unfold last
    split
    · exact mul_nonneg (div_pos (C j).second (mul_pos (R.hq j) (R.hp j))).le
        (positive_bound (C j).hj (clip_nonneg _ _) (enzyme_spec _ _).1)
    · exact hr j
  have sy (h : (C i).pair = false) : R.retained i * (r i - o i) = 0 := by
    have eq : o i = r i := by
      change last (C i) _ _ _ = first (C i) _ _
      simp [last,h]
    rw [eq,sub_self,mul_zero]
  refine ⟨?_,?_,sy⟩
  · intro h
    have e : r i = 0 := by
      change first (C i) _ _ = 0
      simp [first,bound,clip,clip_zero S h]
    change 0 ≤ R.input r o i - R.p i * r i
    rw [e,mul_zero,sub_zero]
    exact Finset.sum_nonneg fun j _ =>
      add_nonneg (mul_nonneg (R.ha i j) (hr j)) (mul_nonneg (R.hb i j) (ho j))
  · intro h
    cases e : (C i).pair with
    | false => exact (sy e).ge
    | true =>
      have g : o i = 0 := by
        change last (C i) _ _ _ = 0
        simp [last,e,bound,clip,clip_zero S h]
      change 0 ≤ R.retained i * (r i - o i)
      rw [g,sub_zero]
      exact mul_nonneg (mul_pos (R.hq i) (R.hp i)).le (hr i)

theorem invariant
    {f : ℝ → State ι} (init : f 0 ∈ simplex C S)
    (hd : ∀ t, HasDerivAt f (drift R C (clip S (f t))) t) :
    ∀ t ∈ Ici (0 : ℝ), f t ∈ simplex C S := by
  let D := fun t => drift R C (clip S (f t))
  have d (i : ι) (t : ℝ) : HasDerivAt (fun a => f a i) (D t i) t :=
    hasDerivAt_pi.mp (hd t) i
  have dx (i : ι) (t : ℝ) : HasDerivAt (fun a => (f a i).1) (D t i).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d i t)
  have dy (i : ι) (t : ℝ) : HasDerivAt (fun a => (f a i).2) (D t i).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d i t)
  intro t ht
  constructor
  · intro i
    have hn := barrier (dy i) (init.1 i).2.1 (fun s => (inward R C S (f s) i).2.1) ht
    refine ⟨barrier (dx i) (init.1 i).1 (fun s => (inward R C S (f s) i).1) ht,hn,?_⟩
    intro single
    have dz (s) : HasDerivAt (fun a => (f a i).2) 0 s :=
      (dy i s).congr_deriv ((inward R C S (f s) i).2.2 single)
    exact (flat (continuous_iff_continuousAt.mpr fun s => (dz s).continuousAt)
      (a := 0) (b := t) (fun s _ => dz s) (right_mem_Icc.mpr ht)).trans ((init.1 i).2.2 single)
  · let M := fun s => ∑ i, ((f s i).1 + (f s i).2)
    have dz (s : ℝ) : HasDerivAt M 0 s := by
      have h : HasDerivAt M (∑ i, ((D s i).1 + (D s i).2)) s :=
        HasDerivAt.fun_sum fun i _ => (dx i s).fun_add (dy i s)
      exact h.congr_deriv (conserved R C _)
    exact (flat (continuous_iff_continuousAt.mpr fun s => (dz s).continuousAt)
      (a := 0) (b := t) (fun s _ => dz s) (right_mem_Icc.mpr ht)).trans init.2


theorem flow_exists (R : Routing ι) (C : ι → Chemistry) (hs : 0 < S)
    {z : State ι} (hz : z ∈ simplex C S) :
    ∃ f, Flow R (laws R C) (simplex C S) f ∧ f 0 = z := by
  obtain ⟨k,M,lip,bdd⟩ := clamped hs.le (drift_smooth R C)
  obtain ⟨f,h0,hd⟩ := global_path lip M bdd z
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have stays := invariant (R := R) (C := C) (S := S) (f := f) (h0.symm ▸ hz) hd
  let g := (drift R C ∘ clip S) ∘ f
  have c : Continuous g := lip.continuous.comp cf
  refine ⟨f,⟨stays,fun i t => (g t i).1,fun i t => (g t i).2,
    fun i => ((continuous_apply i).comp c).fst,fun i => ((continuous_apply i).comp c).snd,
    ?_,?_,?_⟩,h0⟩
  · exact fun i t => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp (hd t) i)
  · exact fun i t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp (hd t) i)
  · intro t ht i
    dsimp only [g,Function.comp_apply]
    rw [clip_eq (stays t ht)]
    exact ⟨rfl,rfl⟩

theorem actual_binding (R : Routing ι) (C : ι → Chemistry)
    (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {z : State ι} (hz : z ∈ simplex C S) (i : ι) :
    binding (C i) (z i).1 (z i).2 (R.p i * firstFlux (laws R C) z i)
      (R.retained i * lastFlux (laws R C) z i) := by
  have p := R.hp i
  have h : 0 < R.retained i := mul_pos (R.hq i) p
  refine ⟨enzyme (C i) (z i),(enzyme_spec _ _).1,
    physical_bal _ (hz.1 i).1 (hz.1 i).2.1,?_,?_⟩
  · change R.p i * first (C i) _ _ = _
    unfold first
    field_simp
  · change R.retained i * last (C i) _ _ _ = _
    cases e : (C i).pair with
    | true =>
      simp only [last,e,ite_true]
      field_simp
    | false =>
      have hq : R.retained i = R.p i := by rw [Routing.retained,sing i e,one_mul]
      simp only [last,e,Bool.false_eq_true,ite_false,hq]
      rfl

theorem rate_eq (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {z : State ι} (hz : z ∈ simplex C S) {f g : ι → ℝ}
    (ok : ∀ i, binding (C i) (z i).1 (z i).2 (f i) (g i)) :
    rate R f g = drift R C z := by
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  have both (i : ι) : f i = R.p i * r i ∧ g i = R.retained i * o i := by
    obtain ⟨e,hp,b,eq1,eq2⟩ := ok i
    obtain ⟨e2,hp2,b2,h1,h2⟩ := actual_binding R C sing hz i
    have ee := physical_unique _ (hz.1 i).1 (hz.1 i).2.1 hp b
    rw [ee] at eq1 eq2
    rw [physical_unique _ (hz.1 i).1 (hz.1 i).2.1 hp2 b2] at h1 h2
    have ff : f i = R.p i * r i := by
      change f i = (C i).c₁ * bound (C i).K (z i).1 (enzyme (C i) (z i)) at eq1
      exact eq1.trans h1.symm
    exact ⟨ff,eq2.trans (by rw [ff]; exact h2.symm)⟩
  have eq1 : (fun j => f j / R.p j) = r := by
    funext i
    exact (div_eq_iff (R.hp i).ne').mpr ((both i).1.trans (mul_comm _ _))
  have eq2 : (fun j => g j / R.retained j) = o := by
    funext i
    exact (div_eq_iff (mul_pos (R.hq i) (R.hp i)).ne').mpr ((both i).2.trans (mul_comm _ _))
  unfold rate
  rw [eq1,eq2]
  funext i
  change (_,_) = (R.input r o i - R.p i * r i,R.retained i * (r i - o i))
  rw [(both i).1,(both i).2,Routing.retained]
  congr 1
  ring


theorem is_solution (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {f : ℝ → State ι} (flow : Flow R (laws R C) (simplex C S) f) : Solution R C S f := by
  intro t ht
  have h := flow.stays t ht
  refine ⟨h,_,_,actual_binding R C sing h,?_⟩
  rw [rate_eq sing h (actual_binding R C sing h)]
  obtain ⟨u,v,_,_,dx,dy,eq⟩ := flow.smooth
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  apply ((dx i t).prodMk (dy i t)).congr_deriv
  exact Prod.ext (eq t ht i).1 (eq t ht i).2

theorem solution_unique (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {f g : ℝ → State ι} (a : Solution R C S f) (b : Solution R C S g) (init : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  obtain ⟨k,M,lip,_⟩ := clamped hs.le (drift_smooth R C)
  have aux {z} (h : Solution R C S z) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt z ((drift R C ∘ clip S) (z t)) (Ici 0) t := by
    obtain ⟨hz,f,g,hb,hd⟩ := h t ht
    rwa [Function.comp_apply,clip_eq hz,← rate_eq sing hz hb]
  exact forward_unique lip (aux a) (aux b) init

end CyclicDualPhos.Q5.Physical
