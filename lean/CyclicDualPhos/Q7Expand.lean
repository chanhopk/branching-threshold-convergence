module
public import CyclicDualPhos.Q7Nodes
/-! Opposite perturbations on two fixed copies. Helpers vanish at q = 1. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical.Scarce.Params
open Fraction
variable {q d : ℝ} (p : Params q d)

def kin2 (hd : 0 < d) : Fin 2 → Chemistry := fun _ => p.pair hd
def kin4 (hd : 0 < d) (hh : 0 < p.H) : Fin 4 → Chemistry :=
  ![p.pair hd,p.pair hd,p.helper hh,p.helper hh]

theorem expand2 (p : Params 1 d) (hd : 0 < d) {r e : ℝ}
    (he : 0 < e) (hr : 0 < r) (hu : r ≤ 1) (hn : p.R r e 1 < 0) :
    two.expands (scalePools (p.kin2 hd) e he) (p.mass r e) := by
  obtain ⟨t,b,c,ht,hpos,fx,fy,_,hc⟩ := p.mode one_pos hd hr hu he hn
  have eq := hc rfl
  subst c
  let a := p.left hd r e he b
  let N : Fin 2 → Node := ![a 1,a (-1)]
  have ok (i) : (N i).Ok := by fin_cases i <;> exact p.left_ok hd he hr hu _ _
  have sing (i) (_ : (N i).P.pair = false) : two.q i = 1 := rfl
  have base : two.rate (fun i => (N i).f) (fun i => (N i).g) = 0 := by
    have bal := congrArg (fun x => e*r*x) p.bal
    rw [two_rate]
    funext i
    fin_cases i <;> ext <;> simp [N,a,left,amp,pair,Node.f,Node.g,Node.emit] <;>
      linarith only [bal]
  have mode : two.rate (fun i => (N i).df) (fun i => (N i).dg) =
      (e*t) • (fun i => (N i).v) := by
    have x := congrArg (fun z => e*z) fx
    have y := congrArg (fun z => e*z) fy
    rw [two_rate]
    funext i
    fin_cases i <;> ext <;> simp [N,a,left,amp,pair,Node.df,Node.dg,Node.emit] <;>
      linarith only [x,y]
  have mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0 := by
    simp [Fin.sum_univ_two,N,a,left]; ring
  have nz : 0 < (N 0).v.1 := by simpa [N,a,left] using hpos
  have step := fixed_expand two N ok sing base (mul_pos he ht) mode mass ⟨0,nz⟩
  have cc : (fun i => (N i).P) = scalePools (p.kin2 hd) e he := by
    funext i; fin_cases i <;> rfl
  have mm : (∑ i, ((N i).z.1 + (N i).z.2)) = p.mass r e := by
    simp [Fin.sum_univ_two,N,a,left,Params.mass,Z,H]; ring
  rwa [cc,mm] at step

theorem expand4 (hq : 0 < q) (lt : q < 1) (hd : 0 < d) (hh : 0 < p.H)
    {r e : ℝ} (he : 0 < e) (hr : 0 < r) (hu : r ≤ 1) (hn : p.R r e 1 < 0) :
    (four q hq lt).expands (scalePools (p.kin4 hd hh) e he) (p.mass r e) := by
  obtain ⟨t,b,c,ht,hpos,fx,fy,fz,_⟩ := p.mode hq hd hr hu he hn
  let a := p.left hd r e he b
  let h := p.right hh r e he c
  let N : Fin 4 → Node := ![a 1,a (-1),h 1,h (-1)]
  let G := four q hq lt
  have ok (i) : (N i).Ok := by
    fin_cases i <;> first | exact p.left_ok hd he hr hu _ _ | exact p.right_ok hh he hr hu _ _
  have sing (i) : (N i).P.pair = false → G.q i = 1 := by
    fin_cases i <;> simp [N,a,h,left,right,amp,pair,helper,G,four]
  have base : G.rate (fun i => (N i).f) (fun i => (N i).g) = 0 := by
    have bal := congrArg (fun x => e*r*x) p.bal
    unfold G
    rw [four_rate]
    funext i
    fin_cases i <;> ext <;> simp [N,a,h,left,right,amp,pair,helper,Node.f,Node.g,Node.emit,H] <;>
      linarith only [bal]
  have mode : G.rate (fun i => (N i).df) (fun i => (N i).dg) =
      (e*t) • (fun i => (N i).v) := by
    have x := congrArg (fun z => e*z) fx
    have y := congrArg (fun z => e*z) fy
    have z := congrArg (fun z => e*z) fz
    unfold G
    rw [four_rate]
    funext i
    fin_cases i <;> ext <;>
      simp [N,a,h,left,right,amp,pair,helper,Node.df,Node.dg,Node.emit] <;>
      linarith only [x,y,z]
  have mass : (∑ i, ((N i).v.1 + (N i).v.2)) = 0 := by
    simp [Fin.sum_univ_four,N,a,h,left,right]; ring
  have nz : 0 < (N 0).v.1 := by simpa [N,a,left] using hpos
  have step := fixed_expand G N ok sing base (mul_pos he ht) mode mass ⟨0,nz⟩
  have cc : (fun i => (N i).P) = scalePools (p.kin4 hd hh) e he := by
    funext i; fin_cases i <;> rfl
  have mm : (∑ i, ((N i).z.1 + (N i).z.2)) = p.mass r e := by
    simp [Fin.sum_univ_four,N,a,h,left,right,Params.mass]; ring
  rwa [cc,mm] at step
end CyclicDualPhos.Q5.Physical.Scarce.Params
