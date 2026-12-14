module
public import CyclicDualPhos.Q5ModeModel
public import CyclicDualPhos.Q5Graph
public import CyclicDualPhos.Q5Bypass

/-! Interpretation of an implicit binding variation as an eigenvector
of the actual reduced vector field. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction Filter Topology

structure Node where
  P : Chemistry
  z : ℝ × ℝ
  v : ℝ × ℝ
  e : ℝ
  j : ℝ
  l : ℝ
  a : ℝ
  b : ℝ

namespace Node
variable (N : Node)

def Ok : Prop :=
  0 < N.e ∧ 0 < N.j ∧ N.e + N.j + N.l = N.P.T ∧
  ((N.P.pair = true ∧ 0 < N.l) ∨ (N.P.pair = false ∧ N.l = 0 ∧ N.b = 0)) ∧
  (N.z.1 - N.j)*N.e = N.P.K*N.j ∧ (N.z.2 - N.l)*N.e = N.P.J*N.l ∧
  (N.v.1 - N.a)*N.e - (N.z.1-N.j)*(N.a+N.b) = N.P.K*N.a ∧
  (N.v.2 - N.b)*N.e - (N.z.2-N.l)*(N.a+N.b) = N.P.J*N.b

def emit (j l : ℝ) := if N.P.pair then N.P.c₂ * l else N.P.c₁ * j
def f := N.P.c₁ * N.j
def g := N.emit N.j N.l
def df := N.P.c₁ * N.a
def dg := N.emit N.a N.b

def E (t : ℝ) := N.e - t * (N.a + N.b)
def X (t : ℝ) := (N.j + t*N.a) * (1 + N.P.K / N.E t)
def Y (t : ℝ) := (N.l + t*N.b) * (1 + N.P.J / N.E t)
def path (t : ℝ) := (N.X t,N.Y t)

theorem coord {e k a b j x u : ℝ} (hp : 0 < e)
    (zero : (x - j) * e = k * j) (var : (u - a) * e - (x - j) * b = k * a) :
    let U := fun t => (j+t*a)*(1+k/(e-t*b))
    U 0 = x ∧ HasDerivAt U u 0 := by
  have h : (e - 0*b) ≠ 0 := by simpa using hp.ne'
  constructor
  · simp only [zero_mul,add_zero,sub_zero]
    field_simp
    linarith
  · have h1 := (hasDerivAt_const (0:ℝ) j).fun_add ((hasDerivAt_id' 0).mul_const a)
    have h2 := (hasDerivAt_const (0:ℝ) e).fun_sub ((hasDerivAt_id' 0).mul_const b)
    have h3 := (hasDerivAt_const (0:ℝ) k).div h2 h
    apply (h1.fun_mul ((hasDerivAt_const _ (1:ℝ)).fun_add h3)).congr_deriv
    simp only [zero_mul,add_zero,sub_zero,one_mul,Pi.div_apply,zero_add]
    field_simp
    linarith only [congrArg (fun v => v*e) var, congrArg (fun v => v*b) zero]

theorem curve (h : N.Ok) : N.path 0 = N.z ∧ HasDerivAt N.path N.v 0 := by
  obtain ⟨p,_,_,_,a,b,c,d⟩ := h
  have x := coord p a c
  have y := coord p b d
  exact ⟨Prod.ext x.1 y.1,HasDerivAt.prodMk x.2 y.2⟩

theorem positive (h : N.Ok) :
    0 < N.z.1 ∧ 0 ≤ N.z.2 ∧ (N.P.pair = true → 0 < N.z.2) ∧
      (N.P.pair = false → N.z.2 = 0 ∧ N.v.2 = 0) := by
  have xx : N.z.1 = N.j * (1+N.P.K/N.e) := by
    simpa [path,X,E] using (congrArg Prod.fst (N.curve h).1).symm
  have yy : N.z.2 = N.l * (1+N.P.J/N.e) := by
    simpa [path,Y,E] using (congrArg Prod.snd (N.curve h).1).symm
  obtain ⟨p,j,_,d,_,_,_,v⟩ := h
  have hk := N.P.hk
  have hj := N.P.hj
  refine ⟨by rw [xx]; positivity,?_⟩
  rcases d with ⟨pair,lp⟩|⟨single,zero,db⟩
  · have hy : 0 < N.z.2 := by rw [yy]; positivity
    exact ⟨hy.le,fun _ => hy,fun no => by simp [pair] at no⟩
  · rw [zero,zero_mul] at yy
    simp only [yy,zero,db,sub_zero,sub_self,zero_mul,mul_zero] at v
    exact ⟨yy.ge,fun no => by simp [single] at no,
      fun _ => ⟨yy,(mul_eq_zero.mp v).resolve_right p.ne'⟩⟩


theorem along (h : N.Ok) :
    ∀ᶠ t in 𝓝 (0:ℝ), first N.P N.P.c₁ (N.path t) = N.f + t*N.df ∧
      last N.P N.P.c₁ N.P.c₂ (N.path t) = N.g + t*N.dg := by
  obtain ⟨ep,jp,tot,d,_,_,_,_⟩ := h
  have pe : ∀ᶠ t in 𝓝 (0:ℝ), 0 < N.E t := by
    have ce : Continuous N.E := by unfold E; fun_prop
    exact ce.continuousAt.eventually (lt_mem_nhds (by simpa [E] using ep))
  have pj : ∀ᶠ t in 𝓝 (0:ℝ), 0 < N.j + t*N.a :=
    (show Continuous (fun t : ℝ => N.j+t*N.a) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using jp))
  have pl : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ N.l + t*N.b := by
    rcases d with ⟨_,lp⟩|⟨_,zero,db⟩
    · exact (show Continuous (fun t : ℝ => N.l+t*N.b) by fun_prop).continuousAt.eventually
        (le_mem_nhds (by simpa using lp))
    · simp [zero,db]
  filter_upwards [pe,pj,pl] with t he hj hl
  have hk := N.P.hk
  have hv := N.P.hj
  have x : 0 ≤ N.X t := by unfold X; positivity
  have y : 0 ≤ N.Y t := by unfold Y; positivity
  have cx : bound N.P.K (N.X t) (N.E t) = N.j + t*N.a := by
    unfold bound X
    field_simp; ring
  have cy : bound N.P.J (N.Y t) (N.E t) = N.l + t*N.b := by
    unfold bound Y
    field_simp; ring
  have e : enzyme N.P (N.path t) = N.E t := by
    symm
    apply physical_unique N.P x y he
    rw [cx,cy]
    unfold E
    linarith
  unfold last first f g df dg emit
  rw [e]
  simp only [path,cx,cy]
  split <;> constructor <;> ring

end Node

variable {ι : Type} [Fintype ι]
def field (G : Graph ι) (C : ι → Chemistry) (z : State ι) :=
  G.rate (fun i => first (C i) (C i).c₁ (z i))
    (fun i => last (C i) (C i).c₁ (C i).c₂ (z i))

theorem field_c1 (G : Graph ι) (C : ι → Chemistry) : ContDiff ℝ 1 (field G C) := by
  have hf (i : ι) : ContDiff ℝ 1 (fun z : State ι => first (C i) (C i).c₁ (z i)) :=
    (first_smooth (C i) _).comp (contDiff_apply ℝ (fun _ : ι => ℝ × ℝ) i)
  have hg (i : ι) : ContDiff ℝ 1
      (fun z : State ι => last (C i) (C i).c₁ (C i).c₂ (z i)) :=
    (last_smooth (C i) _ _).comp (contDiff_apply ℝ (fun _ : ι => ℝ × ℝ) i)
  apply contDiff_pi.mpr
  intro i
  exact ((ContDiff.sum (fun j _ => (contDiff_const.mul (hf j)).add
    (contDiff_const.mul (hg j)))).sub (hf i)).prodMk
      ((contDiff_const.mul (hf i)).sub (hg i))

theorem field_ok (G : Graph ι) (C : ι → Chemistry) (S : ℝ) (z : State ι)
    (h : z ∈ simplex C S) :
    ∃ f g, (∀ i, binding (C i) (z i).1 (z i).2 (f i) (g i)) ∧ field G C z = G.rate f g :=
  ⟨_,_,fun i => ⟨enzyme (C i) (z i),(enzyme_spec _ _).1,
    physical_bal _ (h.1 i).1 (h.1 i).2.1,rfl,rfl⟩,rfl⟩

theorem field_linear (G : Graph ι) (N : ι → Node) (valid : ∀ i, (N i).Ok) :
    let C := fun i => (N i).P
    let z := fun i => (N i).z
    let v := fun i => (N i).v
    field G C z = G.rate (fun i => (N i).f) (fun i => (N i).g) ∧
    fderiv ℝ (field G C) z v = G.rate (fun i => (N i).df) (fun i => (N i).dg) := by
  let C := fun i => (N i).P
  let z := fun i => (N i).z
  let v := fun i => (N i).v
  let path := fun t i => (N i).path t
  let P := G.rate (fun i => (N i).f) (fun i => (N i).g)
  let Q := G.rate (fun i => (N i).df) (fun i => (N i).dg)
  have p0 : path 0 = z := funext fun i => ((N i).curve (valid i)).1
  have pd : HasDerivAt path v 0 := hasDerivAt_pi.mpr fun i => ((N i).curve (valid i)).2
  have he : field G C ∘ path =ᶠ[𝓝 (0:ℝ)] fun t => P + t • Q := by
    filter_upwards [eventually_all.mpr (fun i => (N i).along (valid i))] with t h
    have q1 := fun i => (h i).1
    have q2 := fun i => (h i).2
    simp only [Function.comp_apply,field,C,path,q1,q2]
    funext i
    apply Prod.ext
    · simp only [P,Q,Graph.rate,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      rw [mul_sub,Finset.mul_sum]
      have key :
          ∑ j, (G.A i j * ((N j).f + t*(N j).df) + G.B i j * ((N j).g + t*(N j).dg)) =
          (∑ j, (G.A i j * (N j).f + G.B i j * (N j).g)) +
            ∑ j, t * (G.A i j * (N j).df + G.B i j * (N j).dg) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [key]
      ring
    · simp only [P,Q,Graph.rate,Pi.add_apply,Pi.smul_apply,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      ring
  have atzero := he.self_of_nhds
  simp only [Function.comp_apply,p0,zero_smul,add_zero] at atzero
  have der := ((field_c1 G C).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 pd p0.symm
  have da := (hasDerivAt_const (0:ℝ) P).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const Q)
  exact ⟨atzero,der.unique
    ((da.congr_deriv (by simp : (0 : State ι) + (1:ℝ) • Q = Q)).congr_of_eventuallyEq he)⟩

theorem dual_total [Nonempty ι] (G : Graph ι) (N : ι → Node)
    (valid : ∀ i, (N i).Ok)
    (sing : ∀ i, (N i).P.pair = false → G.q i = 1)
    (base : G.rate (fun i => (N i).f) (fun i => (N i).g) = 0)
    {s : ℝ} (hs : 0 < s)
    (mode : G.rate (fun i => (N i).df) (fun i => (N i).dg) = s • (fun i => (N i).v))
    (mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0)
    (nonzero : ∃ i, 0 < (N i).v.1) :
    ∃ low high, 0 < low ∧ low < high ∧
      G.limits (fun i => (N i).P) low ∧ G.expands (fun i => (N i).P) high := by
  let C := fun i => (N i).P
  let z := fun i => (N i).z
  let v := fun i => (N i).v
  let S := ∑ i, ((z i).1 + (z i).2)
  have h (i) := (N i).positive (valid i)
  have hz : z ∈ simplex C S := ⟨fun i => ⟨(h i).1.le,(h i).2.1,
    fun a => ((h i).2.2.2 a).1⟩,rfl⟩
  have ht : 0 < S := Finset.sum_pos
    (fun i _ => add_pos_of_pos_of_nonneg (h i).1 (h i).2.1) Finset.univ_nonempty
  have nz : v ≠ 0 := by
    obtain ⟨i,hi⟩ := nonzero
    intro eq
    exact hi.ne' (congrArg (fun w : State ι => (w i).1) eq)
  let bound := fun i => G.q i * (C i).c₁ * (C i).J / (C i).c₂
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ bound Finset.univ_nonempty
  have bpos : 0 < bound i := div_pos (mul_pos (mul_pos (G.hq i) (C i).first) (C i).hj)
    (C i).second
  let low := min (S/2) (bound i / 2)
  have hp : 0 < low := lt_min (half_pos ht) (half_pos bpos)
  have lo : low < S := (min_le_left _ _).trans_lt (half_lt_self ht)
  have lin := field_linear G N valid
  have zero : field G C z = 0 := lin.1.trans base
  obtain ⟨f,g,bind,hg⟩ := field_ok G C S z hz
  refine ⟨low,S,hp,lo,?_,z,v,⟨hz,f,g,bind,hg.symm.trans zero⟩,
    fun j => ⟨(h j).1,(h j).2.2.1⟩,nz,mass,fun j a => ((h j).2.2.2 a).2,
    field G C,s,field_c1 G C,field_ok G C S,zero,hs,lin.2.trans mode⟩
  apply graph_limits G C hp sing
  intro j _
  right
  have a : low < bound j := ((min_le_right _ _).trans_lt (half_lt_self bpos)).trans_le
    (least j (Finset.mem_univ j))
  have p := (lt_div_iff₀ (C j).second).mp a
  have z0 := mul_pos (mul_pos (G.hq j) (C j).first) hp
  linarith

end CyclicDualPhos.Q5.Physical
