module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Conditional bridge from an expanding splitting to nonlinear failure
of attraction. The coordinates are on the fixed-total tangent. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Fraction
open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial E] [BaireSpace (E × F)]

theorem escape (T : E × F → E × F) (A : E × F →L[ℝ] E × F)
    (cont : Continuous T) (op : IsOpenMap T) (hd : HasStrictFDerivAt T A 0)
    {c ε : ℝ} (hc : 1 < c) (he : 0 < ε)
    (split : ∀ z : E × F, ‖z.2‖ ≤ ‖z.1‖ →
      (c + ε) * ‖z.1‖ ≤ ‖(A z).1‖ ∧ ‖(A z).2‖ ≤ (c - ε) * ‖z.1‖) :
    Dense {z | ¬ Tendsto (fun n : ℕ => T^[n] z) atTop (𝓝 0)} := by
  obtain ⟨d,hpos,close⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def he)
  let r := d / 2
  have hr : 0 < r := half_pos hpos
  let B := Metric.closedBall (0 : E × F) r
  have step (x y : E × F) (hx : x ∈ B) (hy : y ∈ B)
      (cone : ‖(x-y).2‖ ≤ ‖(x-y).1‖) :
      ‖(T x - T y).2‖ ≤ ‖(T x - T y).1‖ ∧
      c * ‖(x-y).1‖ ≤ ‖(T x - T y).1‖ := by
    have rd : r < d := half_lt_self hpos
    have near : dist (x,y) ((0 : E × F), (0 : E × F)) < d := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_closedBall.mp hx).trans_lt rd)
        ((Metric.mem_closedBall.mp hy).trans_lt rd)
    have err : ‖T x - T y - A (x-y)‖ ≤ ε * ‖x-y‖ := close near
    rw [Prod.norm_def,Prod.norm_def (x-y),max_eq_left cone] at err
    obtain ⟨e₁,e₂⟩ := max_le_iff.mp err
    have high := norm_sub_norm_le (A (x-y)).1 (T x - T y).1
    rw [norm_sub_rev] at high
    have low := norm_sub_norm_le (T x - T y).2 (A (x-y)).2
    have h1 := (split _ cone).1
    have h2 := (split _ cone).2
    change ‖(T x - T y).1 - (A (x-y)).1‖ ≤ _ at e₁
    change ‖(T x - T y).2 - (A (x-y)).2‖ ≤ _ at e₂
    constructor <;> linarith
  let trapped := ⋂ n : ℕ, (T^[n]) ⁻¹' B
  have closed : IsClosed trapped :=
    isClosed_iInter fun n => Metric.isClosed_closedBall.preimage (cont.iterate n)
  have dense : Dense trappedᶜ := by
    rw [dense_iff_inter_open]
    rintro U ho ⟨y,hy⟩
    by_contra hnone
    have stays (x : E × F) (hx : x ∈ U) (n : ℕ) : T^[n] x ∈ B := by
      have ht : x ∈ trapped := by
        by_contra ht
        exact hnone ⟨x,hx,ht⟩
      exact Set.mem_iInter.mp ht n
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hy)
    obtain ⟨a,ha⟩ := exists_norm_eq E (half_pos hδ).le
    let x := y + (a, (0:F))
    have hxy : x-y = (a, (0:F)) := add_sub_cancel_left _ _
    have hx : x ∈ U := by
      apply sub
      rw [Metric.mem_ball,dist_eq_norm,hxy,Prod.norm_def]
      simp only [norm_zero,ha]
      exact max_lt (half_lt_self hδ) hδ
    have expand (n : ℕ) :
        ‖(T^[n] x - T^[n] y).2‖ ≤ ‖(T^[n] x - T^[n] y).1‖ ∧
        c^n * (δ/2) ≤ ‖(T^[n] x - T^[n] y).1‖ := by
      induction n with
      | zero =>
        simp only [Function.iterate_zero_apply,hxy,norm_zero,ha,pow_zero,one_mul]
        exact ⟨(half_pos hδ).le,le_rfl⟩
      | succ n ih =>
        have h := step _ _ (stays x hx n) (stays y hy n) ih.1
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
        exact ⟨h.1,(mul_le_mul_of_nonneg_left ih.2 (by linarith)).trans h.2⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((r+r)/(δ/2)) hc
    have bound (z : E × F) (hz : z ∈ U) : ‖T^[n] z‖ ≤ r := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp (stays z hz n)
    have up := (norm_sub_le (T^[n] x) (T^[n] y)).trans (add_le_add (bound x hx) (bound y hy))
    rw [Prod.norm_def] at up
    exact ((div_lt_iff₀ (half_pos hδ)).mp hn).not_ge
      ((expand n).2.trans (max_le_iff.mp up).1)
  have o (n : ℕ) : IsOpenMap T^[n] := by
    induction n with
    | zero => intro U hU; simpa using hU
    | succ n ih => rw [Function.iterate_succ]; exact ih.comp op
  have good : Dense (⋂ n : ℕ, (T^[n]) ⁻¹' trappedᶜ) :=
    dense_iInter_of_isOpen (fun n => closed.isOpen_compl.preimage (cont.iterate n))
      (fun n => dense.preimage (o n))
  apply good.mono
  intro x hx lim
  obtain ⟨n,hn⟩ := eventually_atTop.1 (lim.eventually (Metric.closedBall_mem_nhds 0 hr))
  have bad : T^[n] x ∉ trapped := Set.mem_iInter.mp hx n
  apply bad
  apply Set.mem_iInter.mpr
  intro m
  change T^[m] (T^[n] x) ∈ B
  rw [← Function.iterate_add_apply]
  exact hn _ (Nat.le_add_left _ _)

end CyclicDualPhos.Q5.Fraction
