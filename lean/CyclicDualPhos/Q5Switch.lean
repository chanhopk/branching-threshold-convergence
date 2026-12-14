module
public import CyclicDualPhos.Q5Mode
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-! Two identical doublets. A helper at each copy is used only for q < 1. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction

def two : Graph (Fin 2) where
  q := fun _ => 1
  A := fun _ _ => 0
  B := ![![0,1],![1,0]]
  hq := fun _ => one_pos
  upper := fun _ => le_rfl
  ha := fun _ _ => le_rfl
  hb := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  split := by intro j; simp
  term := by intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  paths := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact .refl | exact .single (by norm_num)

def splitA (q : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,0,0],![0,0,0,0],![1-q,0,0,0],![0,1-q,0,0]]
def splitB : Fin 4 → Fin 4 → ℝ :=
  ![![0,1,1,0],![1,0,0,1],![0,0,0,0],![0,0,0,0]]

def four (q : ℝ) (hq : 0 < q) (hu : q < 1) : Graph (Fin 4) where
  q := ![q,q,1,1]
  A := splitA q
  B := splitB
  hq := by intro i; fin_cases i <;> simp [hq]
  upper := by intro i; fin_cases i <;> simp [hu.le]
  ha := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [splitA,hu.le]
  hb := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [splitB]
  split := by intro j; fin_cases j <;> simp [Fin.sum_univ_four,splitA]
  term := by intro j; fin_cases j <;> simp [Fin.sum_univ_four,splitB]
  paths := by
    let reach := Relation.ReflTransGen (fun i j => 0 < splitA q j i + splitB j i)
    have a : reach 0 1 := .single (by norm_num [splitA,splitB])
    have b : reach 1 0 := .single (by norm_num [splitA,splitB])
    have c : reach 0 2 := .single (by norm_num [splitA,splitB,hu])
    have d : reach 2 0 := .single (by norm_num [splitA,splitB])
    have e : reach 1 3 := .single (by norm_num [splitA,splitB,hu])
    have f : reach 3 1 := .single (by norm_num [splitA,splitB])
    have into (i : Fin 4) : reach i 0 := by
      fin_cases i
      · exact .refl
      · exact b
      · exact d
      · exact f.trans b
    have out (i : Fin 4) : reach 0 i := by
      fin_cases i
      · exact .refl
      · exact a
      · exact c
      · exact a.trans e
    exact fun i j => (into i).trans (out j)

theorem two_rate (f g : Fin 2 → ℝ) :
    two.rate f g = ![(g 1-f 0,f 0-g 0),(g 0-f 1,f 1-g 1)] := by
  funext i
  fin_cases i <;> simp [two,Graph.rate,Fin.sum_univ_two]

theorem four_rate {q : ℝ} {hq : 0 < q} {hu : q < 1} (f g : Fin 4 → ℝ) :
    (four q hq hu).rate f g =
      ![(g 1+g 2-f 0,q*f 0-g 0),(g 0+g 3-f 1,q*f 1-g 1),
        ((1-q)*f 0-f 2,f 2-g 2),((1-q)*f 1-f 3,f 3-g 3)] := by
  funext i
  fin_cases i <;> simp [four,Graph.rate,Fin.sum_univ_four,splitA,splitB]


def pairNode (P : Chemistry) (X Y J L u v b r : ℝ) : Node :=
  ⟨P,(X,Y),(r*u,r*v),1,J,L,r,r*b⟩

def helpNode (P : Chemistry) (Z H w c r : ℝ) : Node :=
  ⟨P,(Z,0),(r*w,0),H,H,0,r*c,0⟩

theorem same_network {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧
      G.limits C low ∧ G.expands C high := by
  obtain ⟨k,J,L,H,X,Y,Z,_,steady,growth⟩ := bypass_growth hq hu bad 0
  obtain ⟨hk,hj,hl,_,_,cx,cy,ex,ey,ez,pr⟩ := steady
  obtain ⟨s,b,c,u,v,w,hs,hpos,dx,dy,fx,fy,aux⟩ := growth
  let P : Chemistry := ⟨true,1,d,1+J+L,k,1,one_pos,hq.trans bad,by positivity,hk,one_pos⟩
  let a := pairNode P X Y J L u v b
  have ha (r : ℝ) : (a r).Ok := by
    have xx := congrArg (fun m => r*m) dx
    have yy := congrArg (fun m => r*m) dy
    refine ⟨one_pos,hj,rfl,Or.inl ⟨rfl,hl⟩,?_,?_,?_,?_⟩
    all_goals dsimp only [a,pairNode,P]
    · simpa using cx
    · simpa using cy
    · linarith only [xx]
    · linarith only [yy]
  rcases hu.eq_or_lt with eq|lt
  · subst q
    obtain ⟨_,hH,_⟩ := pr.resolve_right (by rintro ⟨h,_⟩; exact lt_irrefl _ h)
    obtain ⟨_,hc,_⟩ := aux.resolve_right (by rintro ⟨h,_⟩; exact lt_irrefl _ h)
    let N : Fin 2 → Node := ![a 1,a (-1)]
    have ok (i) : (N i).Ok := by fin_cases i <;> exact ha _
    have sing (i) (_ : (N i).P.pair = false) : two.q i = 1 := rfl
    have zero : two.rate (fun i => (N i).f) (fun i => (N i).g) = 0 := by
      rw [two_rate]
      funext i
      fin_cases i <;> ext <;> simp [N,a,P,pairNode,Node.f,Node.g,Node.emit] <;> linarith
    have mode : two.rate (fun i => (N i).df) (fun i => (N i).dg) =
        s • (fun i => (N i).v) := by
      rw [two_rate]
      funext i
      fin_cases i <;> ext <;> simp [N,a,P,pairNode,Node.df,Node.dg,Node.emit] <;> linarith
    have mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0 := by
      simp [Fin.sum_univ_two,N,a,pairNode]; ring
    have nz : 0 < (N 0).v.1 := by simpa [N,a,pairNode] using hpos
    obtain ⟨lo,hi,hlo,hhi,low,high⟩ := dual_total two N ok sing zero hs mode mass ⟨0,nz⟩
    refine ⟨2,two,fun i => (N i).P,lo,hi,Or.inl rfl,hlo,hhi,⟨0,1,by decide,rfl,?_⟩,
      ?_,sing,low,high⟩
    · intro i; fin_cases i <;> simp [N,a,pairNode,P]
    · intro i; fin_cases i <;> simp [N,a,pairNode,P,two]
  · obtain ⟨_,hH,_,eh⟩ := pr.resolve_left (by rintro ⟨h,_⟩; exact lt.ne h)
    obtain ⟨_,dz,fz⟩ := aux.resolve_left (by rintro ⟨h,_⟩; exact lt.ne h)
    let D : Chemistry := ⟨false,1,1,H+H,1,1,one_pos,one_pos,by positivity,one_pos,one_pos⟩
    let t := helpNode D Z H w c
    have ht (r : ℝ) : (t r).Ok := by
      refine ⟨hH,hH,?_,Or.inr ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
      all_goals dsimp only [t,helpNode,D]
      · ring
      · simpa [mul_comm] using eh
      · ring
      · linarith only [congrArg (fun m => r*m) dz]
      · ring
    let N : Fin 4 → Node := ![a 1,a (-1),t 1,t (-1)]
    let G := four q hq lt
    have ok (i) : (N i).Ok := by fin_cases i <;> first | exact ha _ | exact ht _
    have sing (i) : (N i).P.pair = false → G.q i = 1 := by
      fin_cases i <;> simp [N,a,t,pairNode,helpNode,P,D,G,four]
    have zero : G.rate (fun i => (N i).f) (fun i => (N i).g) = 0 := by
      unfold G
      rw [four_rate]
      funext i
      fin_cases i <;> ext <;> simp [N,a,t,P,D,pairNode,helpNode,Node.f,Node.g,Node.emit] <;>
        linarith only [ex,ey,ez]
    have mode : G.rate (fun i => (N i).df) (fun i => (N i).dg) =
        s • (fun i => (N i).v) := by
      unfold G
      rw [four_rate]
      funext i
      fin_cases i <;> ext <;> simp [N,a,t,P,D,pairNode,helpNode,Node.df,Node.dg,Node.emit] <;>
        linarith only [fx,fy,fz]
    have mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0 := by
      simp [Fin.sum_univ_four,N,a,t,pairNode,helpNode]; ring
    have nz : 0 < (N 0).v.1 := by simpa [N,a,pairNode] using hpos
    obtain ⟨lo,hi,hlo,hhi,low,high⟩ := dual_total G N ok sing zero hs mode mass ⟨0,nz⟩
    refine ⟨4,G,fun i => (N i).P,lo,hi,Or.inr rfl,hlo,hhi,⟨0,1,by decide,rfl,?_⟩,
      ?_,sing,low,high⟩
    · intro i; fin_cases i <;> simp [N,a,t,pairNode,helpNode,P,D]
    · intro i; fin_cases i <;> simp [N,a,t,pairNode,helpNode,P,D,G,four]

end CyclicDualPhos.Q5.Physical
