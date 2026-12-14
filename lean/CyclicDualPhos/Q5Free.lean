module
public import CyclicDualPhos.Q5PhysicalModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import CyclicDualPhos.Q5Storage
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Free enzyme as a smooth function of site totals. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction Set Filter Topology MeasureTheory

def lift (k x : ℝ) := x * Real.smoothTransition (2 + 8*x/k)

theorem lift_eq {k x : ℝ} (hk : 0 < k) (hx : -k / 8 ≤ x) : lift k x = x := by
  unfold lift
  have h : 1 ≤ 2 + 8*x/k := by field_simp; linarith
  rw [Real.smoothTransition.one_of_one_le h,mul_one]

theorem lift_floor {k : ℝ} (hk : 0 < k) (x : ℝ) : -k/4 ≤ lift k x := by
  unfold lift
  rcases le_total x (-k/4) with h|h
  · have t : 2 + 8*x/k ≤ 0 := by field_simp; linarith
    rw [Real.smoothTransition.zero_of_nonpos t,mul_zero]
    linarith
  rcases le_total x 0 with n|n
  · nlinarith [mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (2+8*x/k)) n]
  · exact le_trans (by linarith : -k/4 ≤ 0) (mul_nonneg n (Real.smoothTransition.nonneg _))

theorem lift_smooth (k : ℝ) : ContDiff ℝ 1 (lift k) := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.mul (h.comp (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => 2+8*x/k)))

def bal (P : Chemistry) (z : (ℝ × ℝ) × ℝ) :=
  z.2 + bound P.K (lift P.K z.1.1) z.2 + bound P.J (lift P.J z.1.2) z.2

def slope (P : Chemistry) (z : ℝ × ℝ) (e : ℝ) :=
  1 + lift P.K z.1 * P.K / (P.K + e)^2 + lift P.J z.2 * P.J / (P.J + e)^2

theorem slope_pos (P : Chemistry) (z : ℝ × ℝ) {e : ℝ} (he : 0 ≤ e) :
    0 < slope P z e := by
  have aux (k x : ℝ) (hk : 0 < k) : -1/4 ≤ lift k x * k / (k+e)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (k+e)^2)).2
    nlinarith [mul_le_mul_of_nonneg_right (lift_floor hk x) hk.le]
  unfold slope
  linarith [aux P.K z.1 P.hk,aux P.J z.2 P.hj]

theorem bal_diff (P : Chemistry) (z : ℝ × ℝ) {e : ℝ} (he : 0 ≤ e) :
    ContDiffAt ℝ 1 (bal P) (z,e) := by
  have hk : P.K + e ≠ 0 := (add_pos_of_pos_of_nonneg P.hk he).ne'
  have hj : P.J + e ≠ 0 := (add_pos_of_pos_of_nonneg P.hj he).ne'
  have sk := lift_smooth P.K
  have sj := lift_smooth P.J
  unfold bal bound
  fun_prop (disch := first | exact hk | exact hj)

theorem bal_d (P : Chemistry) (z : ℝ × ℝ) {e : ℝ} (he : 0 < e) :
    HasDerivAt (fun a => bal P (z,a)) (slope P z e) e := by
  have k := dbound (hasDerivAt_const e (lift P.K z.1)) (hasDerivAt_id' e) P.hk he
  have j := dbound (hasDerivAt_const e (lift P.J z.2)) (hasDerivAt_id' e) P.hj he
  simpa [slope,bal] using ((hasDerivAt_id' e).fun_add k).fun_add j

theorem bal_strict (P : Chemistry) (z : ℝ × ℝ) :
    StrictMonoOn (fun e => bal P (z,e)) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro e he
    exact ((bal_diff P z he).continuousAt.comp (continuousAt_const.prodMk_nhds
      continuousAt_id)).continuousWithinAt
  · intro e he
    rw [interior_Ici] at he
    rw [(bal_d P z he).deriv]
    exact slope_pos P z (le_of_lt he)

theorem free_exists (P : Chemistry) (z : ℝ × ℝ) :
    ∃ e : ℝ, 0 < e ∧ bal P (z,e) = P.T := by
  let b := P.T + P.K + P.J
  have ht := P.ht
  have hk := P.hk
  have hj := P.hj
  have hb : 0 < b := by unfold b; positivity
  have ac (k x : ℝ) (h : 0 < k) : -k/4 ≤ bound k (lift k x) b := by
    have g : b/(k+b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine le_trans (b := -k/4 * (b/(k+b))) ?_
      (mul_le_mul_of_nonneg_right (lift_floor h x) (by positivity))
    nlinarith
  have ub : P.T ≤ bal P (z,b) := by
    have e : b = P.T + P.K + P.J := rfl
    change P.T ≤ b + bound P.K (lift P.K z.1) b + bound P.J (lift P.J z.2) b
    linarith [ac P.K z.1 hk,ac P.J z.2 hj]
  have base : bal P (z,0) = 0 := by simp [bal,bound]
  have hc : ContinuousOn (fun e => bal P (z,e)) (Icc 0 b) := by
    intro e he
    exact ((bal_diff P z he.1).continuousAt.comp (continuousAt_const.prodMk_nhds
      continuousAt_id)).continuousWithinAt
  obtain ⟨e,h,equal⟩ := intermediate_value_Icc hb.le hc
    (show P.T ∈ Icc (bal P (z,0)) (bal P (z,b)) from ⟨base.symm ▸ ht.le,ub⟩)
  refine ⟨e,lt_of_le_of_ne h.1 ?_,equal⟩
  intro ez
  subst e
  exact ht.ne (base.symm.trans equal)


def enzyme (P : Chemistry) (z : ℝ × ℝ) := (free_exists P z).choose

theorem enzyme_spec (P : Chemistry) (z : ℝ × ℝ) :
    0 < enzyme P z ∧ bal P (z,enzyme P z) = P.T :=
  (free_exists P z).choose_spec

theorem scalar_inverse (A : ℝ →L[ℝ] ℝ) (h : 0 < A 1) : A.IsInvertible := by
  let B : ℝ ≃L[ℝ] ℝ := {
    toFun := A
    invFun := fun x => x / A 1
    map_add' := A.map_add
    map_smul' := A.map_smul
    left_inv := fun x => by
      have e : A x = x * A 1 := by simpa using A.map_smul x 1
      change A x / A 1 = x; rw [e,mul_div_cancel_right₀ _ h.ne']
    right_inv := fun x => by
      simpa [div_mul_cancel₀ _ h.ne'] using A.map_smul (x/A 1) 1
    continuous_toFun := A.continuous
    continuous_invFun := continuous_id.div_const _ }
  exact ⟨B,rfl⟩

theorem enzyme_smooth (P : Chemistry) : ContDiff ℝ 1 (enzyme P) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let e := enzyme P z
  have he : 0 < e := (enzyme_spec P z).1
  have hd := bal_diff P z he.le
  have edit := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have id' := (hasDerivAt_const e z).prodMk (hasDerivAt_id' e)
  have pos : 0 < fderiv ℝ (bal P) (z,e) (0,1) := by
    rw [(edit.comp_hasDerivAt e id').unique (bal_d P z he)]
    exact slope_pos P z he.le
  have inv := scalar_inverse
    (fderiv ℝ (bal P) (z,e) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) pos
  let u := hd.implicitFunction one_ne_zero inv
  have hu : ContDiffAt ℝ 1 u z := hd.contDiffAt_implicitFunction one_ne_zero inv
  apply hu.congr_of_eventuallyEq
  have hu0 : u z = e := hd.implicitFunction_apply_self one_ne_zero inv
  have up : ∀ᶠ w in 𝓝 z, 0 < u w :=
    hu.continuousAt.eventually (lt_mem_nhds (hu0.symm ▸ he))
  filter_upwards [up, hd.eventually_apply_implicitFunction one_ne_zero inv] with w hw hh
  apply (bal_strict P w).injOn (enzyme_spec P w).1.le hw.le
  exact (enzyme_spec P w).2.trans (hh.trans (enzyme_spec P z).2).symm


theorem bal_eq {P : Chemistry} {x y : ℝ} (hx : -P.K / 8 ≤ x) (hy : -P.J / 8 ≤ y) (e : ℝ) :
    bal P ((x,y),e) = e + bound P.K x e + bound P.J y e := by
  simp [bal,lift_eq P.hk hx,lift_eq P.hj hy]

theorem physical_bal (P : Chemistry) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let e := enzyme P (x,y)
    e + bound P.K x e + bound P.J y e = P.T := by
  have h := (enzyme_spec P (x,y)).2
  rwa [bal_eq (P := P) (by linarith [P.hk] : -P.K / 8 ≤ x) (by linarith [P.hj] : -P.J / 8 ≤ y)] at h

theorem physical_unique (P : Chemistry) {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e)
    (h : e + bound P.K x e + bound P.J y e = P.T) : e = enzyme P (x,y) := by
  apply (bal_strict P (x,y)).injOn he.le (enzyme_spec P (x,y)).1.le
  dsimp only
  rw [(enzyme_spec P (x,y)).2,bal_eq (P := P) (by linarith [P.hk] : -P.K / 8 ≤ x)
    (by linarith [P.hj] : -P.J / 8 ≤ y)]
  exact h

def anchor (P : Chemistry) (a b y : ℝ) :=
  let e := enzyme P (0,(1+b/a)*y)
  (b/a) * y * (P.K+e) / (P.J+e)

theorem anchor_cont (P : Chemistry) (a b : ℝ) : Continuous (anchor P a b) := by
  have ec := (enzyme_smooth P).continuous
  have ep : ∀ z, 0 < enzyme P z := fun z => (enzyme_spec P z).1
  unfold anchor
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun _ => (add_pos P.hj (ep _)).ne'

theorem anchor_eq (P : Chemistry) {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) :
    let X := anchor P a b y
    let e := enzyme P (X,y)
    0 ≤ X ∧ a * bound P.K X e = b * bound P.J y e := by
  let w := (1+b/a)*y
  let e := enzyme P (0,w)
  have we : 0 ≤ w := by unfold w; positivity
  have ep : 0 < e := (enzyme_spec P (0,w)).1
  have hk := P.hk
  have hj := P.hj
  have hp : 0 ≤ anchor P a b y := by
    change 0 ≤ (b/a)*y*(P.K+e)/(P.J+e)
    positivity
  have h : bound P.K (anchor P a b y) e = (b/a)*bound P.J y e := by
    change bound P.K ((b/a)*y*(P.K+e)/(P.J+e)) e = _
    unfold bound
    field_simp
  have eq : e = enzyme P (anchor P a b y,y) := by
    apply physical_unique P hp hy ep
    rw [h]
    have t : e + bound P.K 0 e + bound P.J w e = P.T := physical_bal P le_rfl we
    rw [← t]
    unfold w bound
    ring
  dsimp only
  rw [← eq,h]
  exact ⟨hp,by field_simp⟩


def makeFlux {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Flux where
  f := fun x y => f (x,y)
  fx := fun x y => fderiv ℝ f (x,y) (1,0)
  fy := fun x y => fderiv ℝ f (x,y) (0,1)
  cf := hf.continuous
  cx := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  cy := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  chain := by
    intro x y u v t hx hy
    have h := (hf.differentiable one_ne_zero (x t,y t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk hx hy)
    apply h.congr_deriv
    have de : (u,v) = u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [de,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

def makeLaw {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (X : ℝ → ℝ) : Law where
  F := makeFlux hf
  g := fun x y => g (x,y)
  gx := fun x y => fderiv ℝ g (x,y) (1,0)
  X := X
  cg := fun _ => ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  dg := fun x y => (hg.differentiable one_ne_zero (x,y)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y))

theorem makeLaw_cb {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {X : ℝ → ℝ} (hc : Continuous X) :
    Continuous ((makeLaw hf hg X).B 0) := by
  let L := makeLaw hf hg X
  have ca : Continuous (fun z : ℝ × ℝ => L.A z.2 z.1) := by
    have dg : Continuous (fun z : ℝ × ℝ => L.gx z.1 z.2) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (((L.F.cx.add dg).div_const 2).sub L.F.cy).comp continuous_swap
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume) (f := fun y z => L.A z y) ca hc
  have c : Continuous (fun y : ℝ => ((0:ℝ),y)) := continuous_const.prodMk continuous_id
  have h := (((hf.continuous.comp c).add (hg.continuous.comp c)).div_const 2).sub ci.neg
  apply h.congr
  intro y
  change (f (0,y) + g (0,y))/2 - (-(∫ z in (0:ℝ)..X y, L.A z y)) =
    (f (0,y) + g (0,y))/2 - (∫ z in X y..0, L.A z y)
  rw [intervalIntegral.integral_symm 0 (X y)]


def first (P : Chemistry) (a : ℝ) (z : ℝ × ℝ) :=
  a * bound P.K z.1 (enzyme P z)

def last (P : Chemistry) (a b : ℝ) (z : ℝ × ℝ) :=
  if P.pair then b * bound P.J z.2 (enzyme P z) else first P a z

theorem first_smooth (P : Chemistry) (a : ℝ) : ContDiff ℝ 1 (first P a) := by
  have ec := enzyme_smooth P
  unfold first bound
  exact contDiff_const.mul (contDiff_fst.mul
    (ec.div (contDiff_const.add ec) (fun z => (add_pos P.hk (enzyme_spec P z).1).ne')))

theorem last_smooth (P : Chemistry) (a b : ℝ) : ContDiff ℝ 1 (last P a b) := by
  have ec := enzyme_smooth P
  unfold last
  split
  · exact contDiff_const.mul (contDiff_snd.mul
      (ec.div (contDiff_const.add ec) (fun z => (add_pos P.hj (enzyme_spec P z).1).ne')))
  · exact first_smooth P a

def law (P : Chemistry) (a b : ℝ) :=
  makeLaw (first_smooth P a) (last_smooth P a b) (anchor P a b)

theorem pair_site (P : Chemistry) (pair : P.pair = true) {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (law P a b).Kinetics (fun u v => enzyme P (u,v)) P.T P.K P.J a b x y := by
  have hc := (enzyme_smooth P).differentiable one_ne_zero
  have xe : -P.K / 8 < x := by linarith [P.hk]
  have ye : -P.J / 8 < y := by linarith [P.hj]
  have eq (w z : ℝ) (hw : -P.K / 8 < w) (hz : -P.J / 8 < z) :
      enzyme P (w,z) + bound P.K w (enzyme P (w,z)) + bound P.J z (enzyme P (w,z)) = P.T := by
    rw [← bal_eq (P := P) hw.le hz.le, (enzyme_spec P _).2]
  have last_eq (w z : ℝ) : (law P a b).g w z = b * bound P.J z (enzyme P (w,z)) := by
    change last P a b (w,z) = _
    simp [last,pair]
  refine ⟨(enzyme_spec P (x,y)).1, ?_, ?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun z => enzyme P (z,y)) x
    fun_prop
  · change DifferentiableAt ℝ (fun z => enzyme P (x,z)) y
    fun_prop
  · filter_upwards [lt_mem_nhds xe] with z hz
    exact ⟨eq z y hz ye,rfl,last_eq z y⟩
  · filter_upwards [lt_mem_nhds ye] with z hz
    exact ⟨eq x z xe hz,rfl,last_eq x z⟩

end CyclicDualPhos.Q5.Physical
