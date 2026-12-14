module
public import CyclicDualPhos.Q5Switch
public import CyclicDualPhos.Q5Trapped

/-! Nonlinear escape and the universal boundary on physical graphs. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Fraction Set

theorem preserves_plane {ι : Type} [Fintype ι] {R : Routing ι} {C : ι → Chemistry}
    {S : ℝ} {f : ℝ → State ι} (init : plane C S (f 0))
    (hd : ∀ t, HasDerivAt f (drift R C (clip S (f t))) t) (t : ℝ) : plane C S (f t) := by
  let D := fun s => drift R C (clip S (f s))
  have d (i : ι) (s : ℝ) : HasDerivAt (fun a => f a i) (D s i) s :=
    hasDerivAt_pi.mp (hd s) i
  have dx (i : ι) (s : ℝ) : HasDerivAt (fun a => (f a i).1) (D s i).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (d i s)
  have dy (i : ι) (s : ℝ) : HasDerivAt (fun a => (f a i).2) (D s i).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (d i s)
  have zero {m : ℝ → ℝ} (z : ∀ s, HasDerivAt m 0 s) : m t = m 0 :=
    is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt) (fun s => (z s).deriv) t 0
  constructor
  · intro i single
    have h (s) : HasDerivAt (fun a => (f a i).2) 0 s :=
      (dy i s).congr_deriv ((inward R C S (f s) i).2.2 single)
    exact (zero h).trans (init.1 i single)
  · let M := fun s => ∑ i, ((f s i).1 + (f s i).2)
    have dM (s) : HasDerivAt M 0 s := by
      have h : HasDerivAt M (∑ i, ((D s i).1 + (D s i).2)) s :=
        HasDerivAt.fun_sum fun i _ => (dx i s).fun_add (dy i s)
      exact h.congr_deriv (conserved R C _)
    exact (zero dM).trans init.2

theorem physical_escape {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Graph ι} {C : ι → Chemistry} {S : ℝ} (hs : 0 < S)
    (sing : ∀ i, (C i).pair = false → G.q i = 1) (grow : G.expands C S) :
    ¬ G.limits C S ∧ ∃ z f, G.steady C S z ∧ interiorState C z ∧ G.sol C S f ∧
      ¬ Tendsto f atTop (𝓝 z) := by
  obtain ⟨z,v,hz,int,nv,mass,pad,W,s,hw,agree,_,sp,eig⟩ := grow
  obtain ⟨R,hq,hr⟩ := routed G
  have si : ∀ i, (C i).pair = false → R.q i = 1 := by rw [hq]; exact sing
  obtain ⟨k,M,lip,bdd⟩ := clamped hs.le (drift_smooth R C)
  choose f init df using fun a => global_path lip M bdd a
  have stays (a) (h : a ∈ simplex C S) : ∀ t ≥ 0, f a t ∈ simplex C S :=
    invariant (R := R) (C := C) (S := S) (f := f a) ((init a).symm ▸ h) (df a)
  have field_eq (x) (hx : x ∈ simplex C S) : W x = drift R C (clip S x) := by
    obtain ⟨u,b,h,e⟩ := agree x hx
    rw [clip_eq hx,e,← hr,rate_eq si hx h]
  have der (x) (ha : x ∈ simplex C S) (t) (ht : 0 ≤ t) :
      HasDerivAt (f x) (W (f x t)) t := by
    rw [field_eq _ (stays x ha t ht)]
    exact df x t
  have keep (x) (h : plane C S x) :=
    preserves_plane (R := R) (C := C) (S := S) (f := f x) ((init x).symm ▸ h) (df x)
  have rev (x t) : f (f x t) (-t) = x := by rw [shift_time lip init df,add_neg_cancel,init]
  obtain ⟨a,ha,fail⟩ := no_attractor hs hz.1 int nv mass pad hw sp eig f
    (initial_cont lip init df) rev keep stays der
  have sol : G.sol C S (f a) := by
    intro t ht
    have h := stays a ha t ht
    obtain ⟨u,b,hb,e⟩ := agree _ h
    refine ⟨h,u,b,hb,?_⟩
    rw [← e]
    exact (der _ ha _ ht).hasDerivWithinAt
  refine ⟨?_,z,f a,hz,int,sol,fail⟩
  rintro ⟨w,_,_,uniq,all⟩
  exact fail ((uniq z hz).symm ▸ (all a ha).2 (f a) sol (init a))

theorem two_totals {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧
      G.limits C low ∧ ¬ G.limits C high ∧
      ∃ z f, G.steady C high z ∧ interiorState C z ∧ G.sol C high f ∧
        ¬ Tendsto f atTop (𝓝 z) := by
  obtain ⟨n,G,C,l,h,hn,lp,lh,pair,typ,sing,low,grow⟩ := same_network hq hu bad
  have ne : Nonempty (Fin n) := ⟨pair.choose⟩
  exact ⟨n,G,C,l,h,hn,lp,lh,pair,typ,sing,low,physical_escape (lp.trans lh) sing grow⟩

theorem universal_iff {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (_hd : 0 < d) :
    d ≤ q ↔ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (G : Graph ι) (C : ι → Chemistry),
      (∀ i, (C i).pair = false → G.q i = 1) →
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₂ = d * (C i).c₁) →
      ∀ S : ℝ, 0 < S → G.limits C S := by
  constructor
  · intro le ι _ _ G C sing typ S hs
    apply graph_limits G C hs sing
    intro i pair
    left
    rw [(typ i pair).1,(typ i pair).2]
    exact mul_le_mul_of_nonneg_right le (C i).first.le
  · intro all
    by_contra! bad
    obtain ⟨n,G,C,l,h,_,lp,lh,pair,typ,sing,_,fail,_⟩ := two_totals hq hu bad
    have ne : Nonempty (Fin n) := ⟨pair.choose⟩
    apply fail (all (Fin n) G C sing _ h (lp.trans lh))
    intro i hp
    obtain ⟨eq,e1,e2⟩ := typ i hp
    exact ⟨eq,by rw [e1,e2,mul_one]⟩

end CyclicDualPhos.Q5.Physical
