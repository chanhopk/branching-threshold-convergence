module
public import CyclicDualPhos.Q5Model

/-! Ordered doublets and conservative routing. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5
open Set MeasureTheory
open scoped BigOperators Interval

/-- For the rapid equilibrium pair, a,b are catalytic rates, u,v occupancies,
s,t the sensitivities of the bound amounts to free enzyme, and m bounds t.
k absorbs the common positive denominator and normalized stationary weight. -/
theorem ordered_slope {a b u v s t m k : ℝ}
    (hb : 0 < b) (hab : b ≤ a) (hu : 0 < u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : t ≤ m) (hk : 0 < k) :
    let fx := k * a * u * (1+t)
    let gx := -(k * b * u * t)
    let fy := -(k * a * s * v)
    0 < fx - gx ∧ (fx - gx) / (2 * (1+2*m)) ≤ (fx+gx)/2 - fy := by
  have ha := hb.trans_le hab
  have hm0 := ht.trans hm
  dsimp
  constructor
  · rw [sub_neg_eq_add]
    positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(1+2*m))).2
    have h1 := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ k*a*u by positivity)
    have h2 := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ k*u*t*(1+m) by positivity)
    have h3 : 0 ≤ k*a*s*v*(1+2*m) := by positivity
    linarith only [h1,h2,h3]

/-- Signed integral comparison in either orientation from an equal-flux anchor. -/
theorem integral_loss {x X γ : ℝ} {H D A : ℝ → ℝ}
    (base : H X = 0)
    (hd : ∀ z ∈ [[X, x]], HasDerivAt H (D z) z)
    (di : IntervalIntegrable D volume X x) (ai : IntervalIntegrable A volume X x)
    (pos : ∀ z ∈ [[X, x]], 0 ≤ D z)
    (gap : ∀ z ∈ [[X, x]], γ * D z ≤ A z) :
    γ * (H x)^2 ≤ H x * ∫ z in X..x, A z := by
  have ft : (∫ z in X..x, D z) = H x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd di,base,sub_zero]
  have aux {l r : ℝ} (hl : l ≤ r) (sub : Icc l r ⊆ [[X, x]])
      (d : IntervalIntegrable D volume l r) (a : IntervalIntegrable A volume l r) :
      0 ≤ (∫ z in l..r, D z) ∧ γ * (∫ z in l..r, D z) ≤ ∫ z in l..r, A z := by
    refine ⟨intervalIntegral.integral_nonneg hl (fun z hz => pos z (sub hz)), ?_⟩
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hl (d.const_mul γ) a (fun z hz => gap z (sub hz))
  rcases le_total X x with h | h
  · have h0 := aux h (by rw [uIcc_of_le h]) di ai
    rw [ft] at h0
    nlinarith only [mul_le_mul_of_nonneg_left h0.2 h0.1]
  · have h0 := aux h (by rw [uIcc_of_ge h]) di.symm ai.symm
    rw [intervalIntegral.integral_symm X x, ft, intervalIntegral.integral_symm X x] at h0
    nlinarith only [mul_le_mul_of_nonneg_left h0.2 h0.1]


variable {ι : Type} [Fintype ι]
theorem balance (p : ι → ℝ) (w : ι → ι → ℝ) (r o I : ι → ℝ)
    (row : ∀ i, ∑ j, w i j = p i) (col : ∀ j, ∑ i, w i j = p j) :
    power p w r o I = -edges w r o / 2 - ∑ i, p i * ((r i - o i) * I i) := by
  have move : (∑ i, ∑ j, w i j * (o j)^2) = ∑ j, p j * (o j)^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, col]
  have expand : edges w r o =
      (∑ i, p i * (r i)^2) - (∑ i, 2 * r i * ∑ j, w i j * o j) +
      (∑ j, p j * (o j)^2) := by
    rw [← move, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← row i, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have local_sum : power p w r o I =
      (∑ i, 2 * r i * ∑ j, w i j * o j)/2 - (∑ i, p i * (r i)^2)/2 -
      (∑ i, p i * (o i)^2)/2 - ∑ i, p i * ((r i - o i)*I i) := by
    simp only [power, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [local_sum, expand]
  ring

theorem dissipate (p : ι → ℝ) (w : ι → ι → ℝ) (r o I : ι → ℝ) (γ : ℝ)
    (hp : ∀ i, 0 < p i)
    (row : ∀ i, ∑ j, w i j = p i) (col : ∀ j, ∑ i, w i j = p j)
    (loss : ∀ i, γ * (r i - o i) ^ 2 ≤ (r i - o i) * I i) :
    power p w r o I ≤ -edges w r o / 2 - γ * inside p r o := by
  rw [balance p w r o I row col, inside, Finset.mul_sum]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (loss i) (hp i).le


/-- With strict marginals on a strongly connected graph, zero power forces
one common stationary-normalized flux. No aperiodicity is required. -/
theorem rigidity (p : ι → ℝ) (w : ι → ι → ℝ) (r o I : ι → ℝ) (γ : ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i j, 0 ≤ w i j) (hg : 0 < γ)
    (row : ∀ i, ∑ j, w i j = p i) (col : ∀ j, ∑ i, w i j = p j)
    (paths : ∀ j i, Relation.ReflTransGen (fun a b => 0 < w b a) j i)
    (loss : ∀ i, γ * (r i - o i) ^ 2 ≤ (r i - o i) * I i) :
    0 ≤ power p w r o I ↔ (∀ i j, r i = o j) := by
  have hn (i j : ι) : 0 ≤ w i j * (r i - o j)^2 :=
    mul_nonneg (hw i j) (sq_nonneg _)
  have hi (i : ι) : 0 ≤ p i * (r i - o i)^2 :=
    mul_nonneg (hp i).le (sq_nonneg _)
  constructor
  · intro h
    have he : 0 ≤ edges w r o :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))
    have hb : 0 ≤ inside p r o := Finset.sum_nonneg (fun i _ => hi i)
    have hd := h.trans (dissipate p w r o I γ hp row col loss)
    have ez : edges w r o = 0 := by linarith [mul_nonneg hg.le hb]
    have iz : inside p r o = 0 := by
      by_contra hne
      have hpos := mul_pos hg (lt_of_le_of_ne hb (Ne.symm hne))
      linarith
    have pair (i : ι) : r i = o i := by
      have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hi k)).mp iz i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zi).resolve_left (hp i).ne'))
    have step (j i : ι) (hij : 0 < w i j) : r i = o j := by
      have zi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Finset.sum_nonneg (fun l _ => hn k l))).mp ez i (Finset.mem_univ i)
      have zj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp zi j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zj).resolve_left hij.ne'))
    intro i j
    induction paths j i with
    | refl => exact pair j
    | @tail b c _ hbc ih => exact (step b c hbc).trans ((pair b).symm.trans ih)
  · intro same
    rw [balance p w r o I row col]
    have hz : edges w r o = 0 := by
      unfold edges
      exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by simp [same i j]))
    have h0 : (∑ i, p i * ((r i - o i)*I i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [same i i])
    simp [hz,h0]

open Filter Topology

theorem horizontal {G dG : ℝ → ℝ → ℝ} (t : ℝ)
    (hc : ∀ a, Continuous (G a))
    (hd : Continuous (fun v : ℝ × ℝ => dG v.1 v.2))
    (hg : ∀ a z, HasDerivAt (fun b => G b z) (dG a z) a) :
    IntervalIntegrable (dG t) volume 0 1 ∧
    HasDerivAt (fun a => ∫ z in (0:ℝ)..1, G a z) (∫ z in (0:ℝ)..1, dG t z) t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hd.continuousOn
  have ht : Continuous (dG t) := hd.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := dG) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun a => (hc a).aestronglyMeasurable)
    ((hc t).intervalIntegrable 0 1) ht.aestronglyMeasurable
    (Eventually.of_forall fun z hz a ha => hC (a,z) ⟨ha,uIoc_subset_uIcc hz⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun z _ a _ => hg a z)

/-- Differentiate a genuine state function along a C¹ path. Compatibility
only asks that the horizontal derivative of B is the vertical derivative of f. -/
theorem potential_deriv (F : Flux) (B : ℝ → ℝ → ℝ)
    (x y u v : ℝ → ℝ) (t : ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (hx : ∀ a, HasDerivAt x (u a) a) (hy : ∀ a, HasDerivAt y (v a) a)
    (cb : Continuous (B 0))
    (hb : ∀ z ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s => B s (y t))
       (F.fy (z * x t) (y t)) (z * x t)) :
    HasDerivAt (fun a => potential F B (x a) (y a))
      (F.f (x t) (y t)*u t + B (x t) (y t)*v t) t := by
  let G := fun a z => x a * F.f (z*x a) (y a)
  let dG := fun a z => u a * F.f (z*x a) (y a) +
    x a * (F.fx (z*x a) (y a)*(z*u a) + F.fy (z*x a) (y a)*v a)
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun a => (hx a).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun a => (hy a).continuousAt
  have cG (a : ℝ) : Continuous (G a) :=
    continuous_const.mul (F.cf.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
  have path : Continuous (fun p : ℝ × ℝ => (p.2*x p.1, y p.1)) :=
    (continuous_snd.mul (cx.comp continuous_fst)).prodMk (cy.comp continuous_fst)
  have cd : Continuous (fun p : ℝ × ℝ => dG p.1 p.2) :=
    ((hu.comp continuous_fst).mul (F.cf.comp path)).add
      ((cx.comp continuous_fst).mul (((F.cx.comp path).mul
        (continuous_snd.mul (hu.comp continuous_fst))).add
        ((F.cy.comp path).mul (hv.comp continuous_fst))))
  have dg (a z : ℝ) : HasDerivAt (fun b => G b z) (dG a z) a :=
    (hx a).fun_mul (F.chain ((hx a).const_mul z) (hy a))
  obtain ⟨hi,hg⟩ := horizontal t cG cd dg
  let Q := fun z => z * u t * F.f (z * x t) (y t) + B (z * x t) (y t) * v t
  have hQ : ∀ z ∈ [[(0 : ℝ), 1]], HasDerivAt Q (dG t z) z := by
    intro z hz
    have hz1 := (hasDerivAt_id' z).mul_const (x t)
    have df := F.chain hz1 (hasDerivAt_const z (y t))
    have db := (hb z hz).comp z hz1
    apply ((((hasDerivAt_id' z).mul_const (u t)).fun_mul df).fun_add
      (db.mul_const (v t))).congr_deriv
    simp only [dG]
    ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hi
  have dy := (intervalIntegral.integral_hasDerivAt_right
    (cb.intervalIntegrable 0 (y t)) (cb.stronglyMeasurableAtFilter _ _) cb.continuousAt).comp
      t (hy t)
  apply (hg.fun_add dy).congr_deriv
  rw [ft]
  simp only [Q,one_mul,zero_mul]
  ring


theorem Law.dfx (L : Law) (x y : ℝ) :
    HasDerivAt (fun z => L.F.f z y) (L.F.fx x y) x := by
  simpa using L.F.chain (hasDerivAt_id' x) (hasDerivAt_const x y)

theorem Law.ca (L : Law) (y : ℝ) : Continuous (fun z => L.A z y) := by
  have c : Continuous (fun z : ℝ => (z,y)) := continuous_id.prodMk continuous_const
  exact (((L.F.cx.comp c).add (L.cg y)).div_const 2).sub (L.F.cy.comp c)

theorem Law.compatible (L : Law) (x y : ℝ) :
    HasDerivAt (fun z => L.B z y) (L.F.fy x y) x := by
  have h := intervalIntegral.integral_hasDerivAt_right ((L.ca y).intervalIntegrable (L.X y) x)
    ((L.ca y).stronglyMeasurableAtFilter _ _) (L.ca y).continuousAt
  apply ((((L.dfx x y).fun_add (L.dg x y)).div_const 2).fun_sub h).congr_deriv
  unfold Law.A
  ring

theorem Law.loss (L : Law) {x y m : ℝ} (valid : L.Valid x y m) :
    (1 / (2*(1+2*m))) * (L.F.f x y - L.g x y)^2 ≤
      (L.F.f x y - L.g x y) * L.corr x y := by
  rcases valid with eq | ⟨base,a,b,hb,hab,data⟩
  · simp [eq]
  let D := fun z => L.F.fx z y - L.gx z y
  have der (z : ℝ) (_ : z ∈ [[L.X y,x]]) :
      HasDerivAt (fun w => L.F.f w y - L.g w y) (D z) z :=
    (L.dfx z y).fun_sub (L.dg z y)
  have dc : Continuous D :=
    (L.F.cx.comp (continuous_id.prodMk continuous_const)).sub (L.cg y)
  have slope (z : ℝ) (hz : z ∈ [[L.X y,x]]) :
      0 < D z ∧ 1/(2*(1+2*m)) * D z ≤ L.A z y := by
    obtain ⟨u,v,s,t,k,hu,hv,hs,ht,hm,hk,e1,e2,e3⟩ := data z hz
    unfold D Law.A
    rw [one_div, ← div_eq_inv_mul,e1,e2,e3]
    exact ordered_slope hb hab hu hv hs ht hm hk
  exact integral_loss (H := fun z => L.F.f z y - L.g z y) (X := L.X y) (x := x)
    (A := fun z => L.A z y) (sub_eq_zero.mpr base) der (dc.intervalIntegrable _ _)
    ((L.ca y).intervalIntegrable _ _) (fun z hz => (slope z hz).1.le) (fun z hz => (slope z hz).2)

/-- Energy derivative on any conservative strongly connected routing
of protected modules, including parallel merging and splitting. -/
theorem network (L : ι → Law) (p : ι → ℝ) (w : ι → ι → ℝ)
    (x y u v : ι → ℝ → ℝ) (t m : ℝ)
    (hp : ∀ i, 0 < p i) (hw : ∀ i j, 0 ≤ w i j) (hm : 0 ≤ m)
    (row : ∀ i, ∑ j, w i j = p i) (col : ∀ j, ∑ i, w i j = p j)
    (paths : ∀ j i, Relation.ReflTransGen (fun a b => 0 < w b a) j i)
    (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i))
    (hx : ∀ i a, HasDerivAt (x i) (u i a) a)
    (hy : ∀ i a, HasDerivAt (y i) (v i a) a)
    (cb : ∀ i, Continuous ((L i).B 0))
    (valid : ∀ i, (L i).Valid (x i t) (y i t) m)
    (du : ∀ i, u i t = (∑ j, w i j * (L j).g (x j t) (y j t)) -
        p i * (L i).F.f (x i t) (y i t))
    (dv : ∀ i, v i t = p i * ((L i).F.f (x i t) (y i t) - (L i).g (x i t) (y i t))) :
    let r := fun i => (L i).F.f (x i t) (y i t)
    let o := fun i => (L i).g (x i t) (y i t)
    DifferentiableAt ℝ (energy L x y) t ∧
    deriv (energy L x y) t ≤ -edges w r o / 2 - 1/(2*(1+2*m)) * inside p r o ∧
    (0 ≤ deriv (energy L x y) t ↔ ∀ i j, r i = o j) := by
  let r := fun i => (L i).F.f (x i t) (y i t)
  let o := fun i => (L i).g (x i t) (y i t)
  let I := fun i => (L i).corr (x i t) (y i t)
  let γ := 1/(2*(1+2*m))
  have hloss : ∀ i, γ * (r i-o i)^2 ≤ (r i-o i)*I i :=
    fun i => (L i).loss (valid i)
  have h : HasDerivAt (energy L x y) (power p w r o I) t := by
    unfold energy power
    apply HasDerivAt.fun_sum
    intro i _
    apply (potential_deriv (L i).F (L i).B (x i) (y i) (u i) (v i) t
      (hu i) (hv i) (hx i) (hy i) (cb i) (fun z _ => (L i).compatible _ _)).congr_deriv
    rw [du i, dv i]
    simp only [Law.B,r,o,I]
    ring
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv]
  exact ⟨dissipate p w r o I γ hp row col hloss,
    rigidity p w r o I γ hp hw (by unfold γ; positivity) row col paths hloss⟩


theorem dbound {K : ℝ} {X E : ℝ → ℝ} {z u v : ℝ}
    (hx : HasDerivAt X u z) (he : HasDerivAt E v z) (hk : 0 < K) (hp : 0 < E z) :
    HasDerivAt (fun t => bound K (X t) (E t))
      (u * (E z / (K + E z)) + (X z * K / (K + E z)^2) * v) z := by
  have hne : K + E z ≠ 0 := by positivity
  apply (hx.fun_mul (he.div ((hasDerivAt_const z K).fun_add he) hne)).congr_deriv
  simp only [Pi.div_apply]
  field_simp
  ring

theorem kinetic_slope (L : Law) (E : ℝ → ℝ → ℝ) {T K J a b x y m : ℝ}
    (hk : 0 < K) (hj : 0 < J) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : y / J ≤ m)
    (eq : L.Kinetics E T K J a b x y) :
    ∃ u v s t k : ℝ,
      0 < u ∧ 0 ≤ v ∧ 0 ≤ s ∧ 0 ≤ t ∧ t ≤ m ∧ 0 < k ∧
      L.F.fx x y = k*a*u*(1+t) ∧ L.gx x y = -(k*b*u*t) ∧ L.F.fy x y = -(k*a*s*v) := by
  obtain ⟨he,dx,dy,X,Y⟩ := eq
  let e := E x y
  let u := e / (K+e)
  let v := e / (J+e)
  let s := x*K / (K+e)^2
  let t := y*J / (J+e)^2
  have ep : 0 < e := he
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ y/J := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) hj]
    have h : J^2 ≤ (J+e)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h hy]
  have den : 0 < 1+s+t := by positivity
  refine ⟨u,v,s,t,1/(1+s+t), by unfold u; positivity, by unfold v; positivity,
    hs,ht,ht'.trans hm,by positivity,?_⟩
  let ex := deriv (fun z => E z y) x
  let ey := deriv (E x) y
  have hdx : HasDerivAt (fun z => E z y) ex x := dx.hasDerivAt
  have hdy : HasDerivAt (E x) ey y := dy.hasDerivAt
  have bx := dbound (hasDerivAt_id' x) hdx hk he
  have cx := dbound (hasDerivAt_const x y) hdx hj he
  have by' := dbound (hasDerivAt_const y x) hdy hk he
  have cy := dbound (hasDerivAt_id' y) hdy hj he
  have balx : ex + (1*u+s*ex) + (0*v+t*ex) = 0 :=
    (((hdx.fun_add bx).fun_add cx).congr_of_eventuallyEq
      (X.mono fun _ h => h.1.symm)).unique (hasDerivAt_const x T)
  have baly : ey + (0*u+s*ey) + (1*v+t*ey) = 0 :=
    (((hdy.fun_add by').fun_add cy).congr_of_eventuallyEq
      (Y.mono fun _ h => h.1.symm)).unique (hasDerivAt_const y T)
  have fx : L.F.fx x y = a*(1*u+s*ex) :=
    (L.dfx x y).unique ((bx.const_mul a).congr_of_eventuallyEq (X.mono fun _ h => h.2.1))
  have gx : L.gx x y = b*(0*v+t*ex) :=
    (L.dg x y).unique ((cx.const_mul b).congr_of_eventuallyEq (X.mono fun _ h => h.2.2))
  have fy0 : HasDerivAt (L.F.f x) (L.F.fy x y) y := by
    simpa using L.F.chain (hasDerivAt_const y x) (hasDerivAt_id' y)
  have fy : L.F.fy x y = a*(0*u+s*ey) :=
    fy0.unique ((by'.const_mul a).congr_of_eventuallyEq (Y.mono fun _ h => h.2.1))
  have ax : ex = -u/(1+s+t) := by apply (eq_div_iff den.ne').2; linarith
  have ay : ey = -v/(1+s+t) := by apply (eq_div_iff den.ne').2; linarith
  rw [fx,gx,fy,ax,ay]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring


theorem Law.Ordered.valid {L : Law} {x y m : ℝ} (h : L.Ordered x y m) :
    L.Valid x y m := by
  rcases h with eq | ⟨base,hx,hX,hy,E,T,K,J,a,b,_,hk,hj,hb,hab,hm,hkine⟩
  · exact Or.inl eq
  refine Or.inr ⟨base,a,b,hb,hab,fun z hz => ?_⟩
  exact kinetic_slope L E hk hj ((le_min hX hx).trans hz.1) hy hm (hkine z hz)

variable {L : ι → Law} {p : ι → ℝ} {w : ι → ι → ℝ} {x y u v : ι → ℝ → ℝ} {m : ℝ}

theorem decay {D : Set ℝ} (h : Run L p w x y u v m D) {t : ℝ} (ht : t ∈ D) :
    let r := fun i => (L i).F.f (x i t) (y i t)
    let o := fun i => (L i).g (x i t) (y i t)
    DifferentiableAt ℝ (energy L x y) t ∧
    deriv (energy L x y) t ≤ -edges w r o / 2 - 1/(2*(1+2*m)) * inside p r o ∧
    (0 ≤ deriv (energy L x y) t ↔ ∀ i j, r i = o j) := by
  exact network L p w x y u v t m h.hp h.hw h.hm h.row h.col h.paths h.hu h.hv
    h.hx h.hy h.cb (fun i => (h.ordered t ht i).valid) (h.du t ht) (h.dv t ht)

theorem zero_velocity {D : Set ℝ} (h : Run L p w x y u v m D) {t : ℝ} (ht : t ∈ D)
    (hd : 0 ≤ deriv (energy L x y) t) : ∀ i, u i t = 0 ∧ v i t = 0 := by
  have equal := (decay h ht).2.2.mp hd
  intro i
  rw [h.du t ht i, h.dv t ht i]
  have hout (j : ι) : (L j).g (x j t) (y j t) = (L i).F.f (x i t) (y i t) :=
    (equal i j).symm
  simp_rw [hout, ← Finset.sum_mul, h.row, sub_self, mul_zero]
  trivial

theorem flat {a b : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t ∈ interior (Icc a b), HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t = f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have df : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc a b) hc.continuousOn df
      (fun z hz => (hd z hz).deriv.le) ha ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc.continuousOn df
      (fun z hz => (hd z hz).deriv.ge) ha ht ht.1)

/-- Even a single return to the initial state forces a constant segment. -/
theorem no_return {a b : ℝ} (h : Run L p w x y u v m (Icc a b))
    (back : ∀ i, x i b = x i a ∧ y i b = y i a) :
    ∀ t ∈ Icc a b, ∀ i, x i t = x i a ∧ y i t = y i a := by
  let V := energy L x y
  have backV : V b = V a := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(back i).1,(back i).2]
  have diff : DifferentiableOn ℝ V (Icc a b) :=
    fun t ht => (decay h ht).1.differentiableWithinAt
  have mono : AntitoneOn V (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) diff.continuousOn
      (diff.mono interior_subset)
    intro z hz
    have hz' := interior_subset hz
    let r := fun i => (L i).F.f (x i z) (y i z)
    let o := fun i => (L i).g (x i z) (y i z)
    have he : 0 ≤ edges w r o := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (h.hw i j) (sq_nonneg _)
    have hi : 0 ≤ inside p r o :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h.hp i).le (sq_nonneg _)
    have hm := h.hm
    exact (decay h hz').2.1.trans (sub_nonpos.mpr
      ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (by norm_num)).trans
       (mul_nonneg (by positivity) hi)))
  have constant (t) (ht : t ∈ Icc a b) : V t = V a := by
    have hab := ht.1.trans ht.2
    apply le_antisymm (mono (left_mem_Icc.mpr hab) ht ht.1)
    exact backV.ge.trans (mono ht (right_mem_Icc.mpr hab) ht.2)
  have rest (z) (hz : z ∈ interior (Icc a b)) := by
    have eq : V =ᶠ[𝓝 z] fun _ => V a :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hz) constant
    have hd : HasDerivAt V 0 z := (hasDerivAt_const z (V a)).congr_of_eventuallyEq eq
    exact zero_velocity h (interior_subset hz) hd.deriv.ge
  intro t ht i
  exact ⟨flat (continuous_iff_continuousAt.mpr fun z => (h.hx i z).continuousAt)
            (fun z hz => (h.hx i z).congr_deriv (rest z hz i).1) ht,
         flat (continuous_iff_continuousAt.mpr fun z => (h.hy i z).continuousAt)
            (fun z hz => (h.hy i z).congr_deriv (rest z hz i).2) ht⟩

end CyclicDualPhos.Q5
