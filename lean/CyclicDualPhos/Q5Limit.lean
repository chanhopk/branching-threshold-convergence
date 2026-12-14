module
public import CyclicDualPhos.Q5Storage

/-! A compact-class argument for convergence without a rate. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5
open Set Filter Topology MeasureTheory

section
variable {Z : Type} [MetricSpace Z] {K : Set Z} {V D : Z → ℝ}

def Descent (K : Set Z) (V D : Z → ℝ) (f : ℝ → Z) : Prop :=
  ∀ t ∈ Ici (0:ℝ), f t ∈ K ∧ DifferentiableAt ℝ (V ∘ f) t ∧
    deriv (V ∘ f) t ≤ -D (f t)

omit [MetricSpace Z] in
theorem minimum_zero (hD : ∀ z ∈ K, 0 ≤ D z)
    (start : ∀ z ∈ K, ∃ f, Descent K V D f ∧ f 0 = z)
    {z : Z} (hz : z ∈ K) (hmin : IsMinOn V K z) : D z = 0 := by
  obtain ⟨f,hd,rfl⟩ := start z hz
  have h := hd 0 le_rfl
  have hn : 0 ≤ deriv (V ∘ f) 0 := by
    apply ge_of_tendsto h.2.1.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hmin (hd t ht'.le).1))
  linarith only [hn,h.2.2,hD (f 0) hz]

theorem compact_limit (kc : IsCompact K) (cv : ContinuousOn V K) (cd : ContinuousOn D K)
    (hD : ∀ z ∈ K, 0 ≤ D z)
    (start : ∀ z ∈ K, ∃ f, Descent K V D f ∧ f 0 = z)
    (uniq : ∀ z ∈ K, ∀ w ∈ K, D z = 0 → D w = 0 → z = w)
    {z : Z} (hz : z ∈ K) (hz0 : D z = 0)
    {f : ℝ → Z} (hf : Descent K V D f) : Tendsto f atTop (𝓝 z) := by
  have df : DifferentiableOn ℝ (V ∘ f) (Ici 0) :=
    fun t ht => (hf t ht).2.1.differentiableWithinAt
  have mono : AntitoneOn (V ∘ f) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) df.continuousOn (df.mono interior_subset)
      fun t ht => (hf t (interior_subset ht)).2.2.trans
        (neg_nonpos.mpr (hD _ (hf t (interior_subset ht)).1))
  obtain ⟨z',hz',min'⟩ := kc.exists_isMinOn ⟨z,hz⟩ cv
  have eq := uniq z' hz' z hz (minimum_zero hD start hz' min') hz0
  subst z'
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let outside := K ∩ {w | ε ≤ dist w z}
  by_cases hn : outside.Nonempty
  · have ko : IsCompact outside := kc.inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))
    obtain ⟨b,hb,mb⟩ := ko.exists_isMinOn hn (cv.mono inter_subset_left)
    have vl : V z < V b := by
      refine lt_of_le_of_ne (min' hb.1) ?_
      intro eqv
      have bm : IsMinOn V K b := fun w hw => eqv.ge.trans (min' hw)
      have bz := uniq b hb.1 z hz (minimum_zero hD start hb.1 bm) hz0
      have : ε ≤ dist b z := hb.2
      rw [bz,dist_self] at this
      exact he.not_ge this
    let bad := K ∩ V ⁻¹' Ici (V b)
    have compact : IsCompact bad :=
      kc.of_isClosed_subset (cv.preimage_isClosed_of_isClosed kc.isClosed isClosed_Ici)
        inter_subset_left
    obtain ⟨c,hc,mc⟩ := compact.exists_isMinOn ⟨b,hb.1,le_rfl⟩ (cd.mono inter_subset_left)
    have pos : 0 < D c := by
      refine lt_of_le_of_ne (hD c hc.1) ?_
      intro ez
      have cz := uniq c hc.1 z hz ez.symm hz0
      have : V b ≤ V c := hc.2
      exact vl.not_ge (cz ▸ this)
    have small : ∃ t : ℝ, 0 ≤ t ∧ V (f t) < V b := by
      by_contra! fail
      let G := fun t => (V ∘ f) t + D c * t
      have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
          HasDerivAt G (deriv (V ∘ f) t + D c) t := by
        simpa [G] using (hf t ht).2.1.hasDerivAt.fun_add ((hasDerivAt_id' t).const_mul (D c))
      have mm : AntitoneOn G (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          have hlow : D c ≤ D (f t) := mc ⟨(hf t ht').1,fail t ht'⟩
          rw [(hd t ht').deriv]
          linarith only [hlow, (hf t ht').2.2]
      let T := (V (f 0) - V b + 1) / D c
      have T0 : 0 ≤ T := div_nonneg (by linarith [fail 0 le_rfl]) pos.le
      have hT := mm (show (0:ℝ) ∈ Ici 0 from le_rfl) (show T ∈ Ici (0:ℝ) from T0) T0
      have ht : D c * T = V (f 0) - V b + 1 := mul_div_cancel₀ _ pos.ne'
      simp only [G,Function.comp_apply,mul_zero,add_zero] at hT
      linarith only [ht,hT,fail T T0]
    obtain ⟨t,ht,lt⟩ := small
    filter_upwards [eventually_ge_atTop t] with s hs
    have hs' : s ∈ Ici (0:ℝ) := ht.trans hs
    apply lt_of_not_ge
    intro far
    exact lt.not_ge ((mb ⟨(hf s hs').1,far⟩).trans (mono ht hs' hs))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact lt_of_not_ge fun far => hn ⟨f t,(hf t ht).1,far⟩

end
variable {ι : Type} [Fintype ι] {L : ι → Law} {p : ι → ℝ}
  {w : ι → ι → ℝ} {m : ℝ} {K : Set (State ι)}

theorem orbit_descent {f : ℝ → State ι} (h : Orbit L p w m K f) :
    Descent K (value L) (penalty L p w m) f := by
  obtain ⟨hk,u,v,hr⟩ := h
  intro t ht
  have hd := decay hr ht
  refine ⟨hk t ht,hd.1,?_⟩
  unfold penalty
  rw [neg_add, ← neg_div, ← sub_eq_add_neg]
  exact hd.2.1

/-- A compact class of forward-complete solutions with at most one
common normalized flux state has exactly one, and every solution tends to it. -/
theorem convergence
    (kc : IsCompact K) (ne : K.Nonempty)
    (cv : ContinuousOn (value L) K) (cd : ContinuousOn (penalty L p w m) K)
    (start : ∀ z ∈ K, ∃ f, Orbit L p w m K f ∧ f 0 = z)
    (one : ∀ z ∈ K, ∀ b ∈ K, common L z → common L b → z = b) :
    ∃ z ∈ K, common L z ∧ (∀ b ∈ K, common L b → b = z) ∧
      ∀ f, Orbit L p w m K f → Tendsto f atTop (𝓝 z) := by
  obtain ⟨z,hz,minz⟩ := kc.exists_isMinOn ne cv
  obtain ⟨f,⟨_,u,v,h⟩,_⟩ := start z hz
  have nn (b : State ι) (_ : b ∈ K) : 0 ≤ penalty L p w m b := by
    have hm := h.hm
    unfold penalty
    apply add_nonneg
    · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (h.hw i j) (sq_nonneg _)) (by norm_num)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (h.hp i).le (sq_nonneg _))
  have zero (b : State ι) (hb : penalty L p w m b = 0) : common L b := by
    let r := firstFlux L b
    let o := lastFlux L b
    let γ := 1 / (2 * (1 + 2 * m))
    let I := fun i => γ * (r i - o i)
    have hm := h.hm
    have aux : power p w r o I = -penalty L p w m b := by
      rw [balance p w r o I h.row h.col]
      change _ = -(edges w r o / 2 + γ * inside p r o)
      rw [neg_add, ← neg_div, ← sub_eq_add_neg,inside,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold I
      ring
    apply (rigidity p w r o I γ h.hp h.hw (by unfold γ; positivity)
      h.row h.col h.paths (fun i => le_of_eq (by unfold I; ring))).mp
    rw [aux,hb,neg_zero]
  have init : ∀ b ∈ K, ∃ f, Descent K (value L) (penalty L p w m) f ∧ f 0 = b := by
    intro b hb
    obtain ⟨g,hg,e⟩ := start b hb
    exact ⟨g,orbit_descent hg,e⟩
  have mz := minimum_zero nn init hz minz
  have cz := zero z mz
  refine ⟨z,hz,cz,fun b hb cb => one b hb z hz cb cz,fun g hg => ?_⟩
  exact compact_limit kc cv cd nn init
    (fun b h1 c h2 eb ec => one b h1 c h2 (zero b eb) (zero c ec)) hz mz (orbit_descent hg)

theorem larger_pool (P : Pool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hp : 0 < P.free b b) :
    (P.state a a).1 + (P.state a a).2 < (P.state b b).1 + (P.state b b).2 := by
  have h1 := mul_lt_mul_of_pos_left hab P.ha
  have h2 := mul_le_mul_of_nonneg_left hab.le P.hb
  have hd : P.free b b ≤ P.free a a :=
    sub_le_sub_left (add_le_add h1.le h2) _
  have hu := div_le_div_of_nonneg_left P.hK.le hp hd
  have hv := div_le_div_of_nonneg_left P.hJ.le hp hd
  have pa := P.ha
  have pb := P.hb
  have pk := P.hK
  have pj := P.hJ
  have hh := hp.trans_le hd
  have h0 := ha.trans hab.le
  exact add_lt_add_of_lt_of_le
    ((mul_lt_mul_of_pos_right h1 (by positivity : 0 < 1 + P.K / P.free a a)).trans_le
      (mul_le_mul_of_nonneg_left (add_le_add_right hu 1) (by positivity)))
    (mul_le_mul h2 (add_le_add_right hv 1) (by positivity) (by positivity))

theorem single_state [Nonempty ι] (P : ι → Pool) (S : ℝ) {z b : State ι}
    (hz : Compatible L P S z) (hb : Compatible L P S b)
    (cz : common L z) (cb : common L b) : z = b := by
  let j : ι := Classical.arbitrary ι
  have show_state (q : State ι) (hq : Compatible L P S q) (cq : common L q) (i : ι) :
      let r := lastFlux L q j
      0 ≤ r ∧ 0 < (P i).free r r ∧ q i = (P i).state r r := by
    have e : lastFlux L q i = lastFlux L q j := (cq i i).symm.trans (cq i j)
    have h := hq.2 i
    dsimp only at h
    rw [cq i j,e] at h
    exact ⟨h.1,h.2.2⟩
  have less (q w : State ι) (h : Compatible L P S q) (g : Compatible L P S w)
      (c : common L q) (d : common L w) (hlt : lastFlux L q j < lastFlux L w j) : False := by
    have H : (∑ i, ((q i).1 + (q i).2)) < ∑ i, ((w i).1 + (w i).2) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hq := show_state q h c i
      have hw := show_state w g d i
      rw [hq.2.2,hw.2.2]
      exact larger_pool (P i) hq.1 hlt hw.2.1
    rw [h.1,g.1] at H
    exact lt_irrefl _ H
  have e := le_antisymm (le_of_not_gt (less b z hb hz cb cz)) (le_of_not_gt (less z b hz hb cz cb))
  funext i
  rw [(show_state z hz cz i).2.2,(show_state b hb cb i).2.2,e]

theorem continuous_value (cb : ∀ i, Continuous ((L i).B 0)) :
    Continuous (value L) := by
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun z : State ι => (z i).1) := (continuous_apply i).fst
  have k : Continuous (fun z : State ι => (z i).2) := (continuous_apply i).snd
  have c : Continuous (fun q : State ι × ℝ => (q.2 * (q.1 i).1, (q.1 i).2)) :=
    (continuous_snd.mul (h.comp continuous_fst)).prodMk (k.comp continuous_fst)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => (z i).1 * (L i).F.f (t * (z i).1) (z i).2) (μ := volume)
    ((h.comp continuous_fst).mul ((L i).F.cf.comp c)) 0 1).add
      ((intervalIntegral.continuous_primitive (μ := volume) (cb i).intervalIntegrable 0).comp k)

theorem continuous_penalty (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2)) :
    Continuous (penalty L p w m) := by
  have r (i : ι) : Continuous (fun z => firstFlux L z i) := (L i).F.cf.comp (continuous_apply i)
  have o (i : ι) : Continuous (fun z => lastFlux L z i) := (cg i).comp (continuous_apply i)
  exact (Continuous.div_const (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (((r i).sub (o j)).pow 2)) 2).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((r i).sub (o i)).pow 2)))

/-- No assumed energy comparison, asymptotic limit or uniqueness.
Existence of admissible orbits and compatibility with fixed physical
pools on a compact nonempty class are explicit hypotheses. -/
theorem class_limit [Nonempty ι] (P : ι → Pool) (S : ℝ)
    (kc : IsCompact K) (ne : K.Nonempty)
    (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2))
    (compat : ∀ z ∈ K, Compatible L P S z)
    (start : ∀ z ∈ K, ∃ f, Orbit L p w m K f ∧ f 0 = z) :
    ∃ z ∈ K, common L z ∧ (∀ b ∈ K, common L b → b = z) ∧
      ∀ f, Orbit L p w m K f → Tendsto f atTop (𝓝 z) := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨_,⟨_,_,_,h⟩,_⟩ := start z hz
  exact convergence kc ⟨z,hz⟩ (continuous_value h.cb).continuousOn
    (continuous_penalty cg).continuousOn start
    (fun _ h1 _ h2 => single_state P S (compat _ h1) (compat _ h2))

end CyclicDualPhos.Q5
