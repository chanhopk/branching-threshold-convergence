module
public import CyclicDualPhos.Q5Boundary

/-! All limits of physical solutions are stationary. Uniqueness of a
stationary state needs no ordering, even for the adverse high total. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Set Fraction

section
variable {ι : Type} [Fintype ι] {R : Routing ι} {C : ι → Chemistry}
  {S : ℝ}

theorem stationary_common {z : State ι} (hz : drift R C z = 0) :
    common (laws R C) z := by
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  have dx (i : ι) : R.input r o i - R.p i * r i = 0 :=
    congrArg (fun a : State ι => (a i).1) hz
  have dy (i : ι) : R.retained i * (r i - o i) = 0 :=
    congrArg (fun a : State ι => (a i).2) hz
  have same (i : ι) : r i - o i = 0 :=
    (mul_eq_zero.mp (dy i)).resolve_left (mul_pos (R.hq i) (R.hp i)).ne'
  have id := accounting R r o (fun _ => 0)
  simp only [dx,dy,mul_zero,add_zero,Finset.sum_const_zero,sub_zero] at id
  apply (cost_zero R (laws R C) (le_refl (0:ℝ)) z).mp
  change edges R.A r r / 2 + edges R.B r o / 2 + _ * inside R.retained r o = 0
  have h : edges R.A r r / 2 + edges R.B r o / 2 = 0 := by linarith
  simp [h,inside,same]

theorem limit_rest (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {f : ℝ → State ι} (sol : Solution R C S f) {w : State ι} (lim : Tendsto f atTop (𝓝 w)) :
    SteadyState R C S w := by
  have hw : w ∈ simplex C S :=
    (simplex_compact C hs.le).isClosed.mem_of_tendsto lim
      (eventually_of_mem (Ici_mem_atTop (0:ℝ)) fun t ht => (sol t ht).1)
  obtain ⟨k,M,lip,bdd⟩ := clamped hs.le (drift_smooth R C)
  choose g init dg using fun a => global_path lip M bdd a
  have same : EqOn f (g (f 0)) (Ici 0) := by
    apply forward_unique lip _ (fun t _ => (dg (f 0) t).hasDerivWithinAt) (init _).symm
    intro t ht
    obtain ⟨ha,u,v,hb,d⟩ := sol t ht
    rwa [Function.comp_apply,clip_eq ha,← rate_eq sing ha hb]
  have gl : Tendsto (g (f 0)) atTop (𝓝 w) := lim.congr'
    (eventually_of_mem (Ici_mem_atTop (0:ℝ)) fun _ ht => same ht)
  have fixed (s : ℝ) : g w s = w := by
    have tr : Tendsto (fun t : ℝ => t+s) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b-s)] with t ht
      linarith
    have left : Tendsto (fun t => g (g (f 0) t) s) atTop (𝓝 (g w s)) :=
      ((initial_cont lip init dg s).tendsto w).comp gl
    have right : Tendsto (fun t => g (g (f 0) t) s) atTop (𝓝 w) :=
      (gl.comp tr).congr' (Eventually.of_forall fun t => (shift_time lip init dg _ t s).symm)
    exact tendsto_nhds_unique left right
  have h := dg w 0
  rw [show g w = (fun _ => w) from funext fixed] at h
  have d := h.unique (hasDerivAt_const 0 w)
  change drift R C (clip S w) = 0 at d
  rw [clip_eq hw] at d
  exact rest sing hw (stationary_common d)

theorem single_steady [Nonempty ι] (hs : 0 < S)
    (sing : ∀ i, (C i).pair = false → R.q i = 1) {z w : State ι}
    (hz : SteadyState R C S z) (hw : SteadyState R C S w) : z = w := by
  have eq {x} (h : SteadyState R C S x) : common (laws R C) x := by
    obtain ⟨inK,f,g,b,d⟩ := h
    rw [rate_eq sing inK b] at d
    exact stationary_common d
  exact single_state (physicalPool R C) S (inverse_law (realize hs sing) z hz.1)
    (inverse_law (realize hs sing) w hw.1) (eq hz) (eq hw)
end

theorem no_limit {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Graph ι} {C : ι → Chemistry} {S : ℝ} (hs : 0 < S)
    (sing : ∀ i, (C i).pair = false → G.q i = 1) (grow : G.expands C S) :
    (∃! z, G.steady C S z) ∧ ∃ f, G.sol C S f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  obtain ⟨_,z,f,hz,_,sol,fail⟩ := physical_escape hs sing grow
  obtain ⟨R,hq,hr⟩ := routed G
  have si : ∀ i, (C i).pair = false → R.q i = 1 := by rw [hq]; exact sing
  have eq (w) : SteadyState R C S w ↔ G.steady C S w := by
    unfold SteadyState Graph.steady
    simp_rw [hr]
  have one (w) (h : G.steady C S w) := single_steady hs si ((eq w).mpr h) ((eq z).mpr hz)
  refine ⟨⟨z,hz,one⟩,f,sol,?_⟩
  intro w lim
  have sf : Solution R C S f := by
    unfold Solution
    simp_rw [hr]
    exact sol
  have rest' := (eq w).mp (limit_rest hs si sf lim)
  exact fail (one w rest' ▸ lim)

theorem switch_failure {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧ G.limits C low ∧
      G.expands C high ∧ (∃! z, G.steady C high z) ∧
      ∃ f, G.sol C high f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  obtain ⟨n,G,C,l,h,hn,lp,lh,pair,typ,sing,low,grow⟩ := same_network hq hu bad
  have ne : Nonempty (Fin n) := ⟨pair.choose⟩
  exact ⟨n,G,C,l,h,hn,lp,lh,pair,typ,sing,low,grow,no_limit (lp.trans lh) sing grow⟩

end CyclicDualPhos.Q5.Physical
