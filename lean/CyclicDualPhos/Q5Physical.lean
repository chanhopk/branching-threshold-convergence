module
public import CyclicDualPhos.Q5Dynamics

/-! Physical closed-simplex results, including global existence at the boundary. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Physical
open Fraction Set Filter Topology

variable {ι : Type} [Fintype ι] {R : Routing ι} {C : ι → Chemistry}
  {S : ℝ}

theorem rest (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {z : State ι} (hz : z ∈ simplex C S) (eq : common (laws R C) z) :
    SteadyState R C S z := by
  refine ⟨hz,_,_,actual_binding R C sing hz,?_⟩
  rw [rate_eq sing hz (actual_binding R C sing hz)]
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  funext i
  refine Prod.ext ?_ ?_
  · change (∑ j, (R.A i j * r j + R.B i j * o j)) - R.p i * r i = 0
    have e (j : ι) : o j = r i := (eq i j).symm
    have a (j : ι) : r j = r i := (eq j j).trans (e j)
    apply sub_eq_zero.mpr
    conv_rhs => rw [← R.row i,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [a j,e j,add_mul]
  · change R.retained i * (r i - o i) = 0
    have e : r i = o i := eq i i
    rw [e,sub_self,mul_zero]

theorem interior_state (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    {z : State ι} (hz : z ∈ simplex C S) (eq : common (laws R C) z) :
    interiorState C z := by
  have hp := inverse_law (realize hs sing) z hz
  let P := physicalPool R C
  let r := firstFlux (laws R C) z
  let o := lastFlux (laws R C) z
  intro i
  have pos : 0 < r i := by
    refine lt_of_le_of_ne (hp.2 i).1 ?_
    intro e
    have all (j : ι) : z j = 0 := by
      have og : lastFlux (laws R C) z j = 0 := (eq i j).symm.trans e.symm
      have rg := (eq j j).trans og
      have q := (hp.2 j).2.2.2
      rw [q,rg,og]
      simp [Pool.state]
    have tot := hp.1
    simp [all] at tot
    linarith
  have pos' : 0 < o i := pos.trans_eq (eq i i)
  have free : 0 < (P i).free (r i) (o i) := (hp.2 i).2.2.1
  have e : z i = (P i).state (r i) (o i) := (hp.2 i).2.2.2
  rw [e]
  have ha := (P i).ha
  have hk := (P i).hK
  have hj := (P i).hJ
  dsimp only [Pool.state]
  refine ⟨by positivity,fun pair => ?_⟩
  have hb : 0 < (P i).b := by
    simp only [P,physicalPool,pair,ite_true]
    exact div_pos (mul_pos (R.hq i) (R.hp i)) (C i).second
  positivity

theorem transfer (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    (h : ∃ z ∈ simplex C S, common (laws R C) z ∧
      (∀ w ∈ simplex C S, common (laws R C) w → w = z) ∧
      ∀ f, Flow R (laws R C) (simplex C S) f → Tendsto f atTop (𝓝 z)) :
    Limits R C S := by
  obtain ⟨z,hz,eq,_,conv⟩ := h
  have all {f} (sol : Solution R C S f) : Tendsto f atTop (𝓝 z) := by
    obtain ⟨g,hg,h0⟩ := flow_exists R C hs (sol 0 le_rfl).1
    have same := solution_unique hs sing (is_solution sing hg) sol h0
    exact (conv g hg).congr' (eventually_of_mem (Ici_mem_atTop (0 : ℝ))
      (fun _ ht => same ht))
  refine ⟨z,rest sing hz eq,interior_state hs sing hz eq,?_,?_⟩
  · rintro w ⟨hw,f,g,b,v⟩
    have sol : Solution R C S (fun _ => w) := by
      refine fun t _ => ⟨hw,f,g,b,?_⟩
      rw [v]
      exact (hasDerivAt_const t w).hasDerivWithinAt
    exact tendsto_nhds_unique tendsto_const_nhds (all sol)
  · intro a ha
    obtain ⟨f,hf,e⟩ := flow_exists R C hs ha
    exact ⟨⟨f,is_solution sing hf,e⟩,fun g hg _ => all hg⟩

theorem anchor_reg (R : Routing ι) (C : ι → Chemistry) (i : ι) :
    Continuous ((laws R C i).B 0) :=
  makeLaw_cb (first_smooth _ _) (last_smooth _ _ _) (anchor_cont _ _ _)

theorem terminal_reg (R : Routing ι) (C : ι → Chemistry) (i : ι) :
    Continuous (fun z : ℝ × ℝ => (laws R C i).g z.1 z.2) :=
  (last_smooth _ _ _).continuous

section
variable [Nonempty ι] (R : Routing ι) (C : ι → Chemistry) {S : ℝ}

theorem physical_order (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    (ord : ∀ i, (C i).pair = true → (C i).c₂ ≤ R.q i * (C i).c₁) :
    Limits R C S := by
  apply transfer hs sing
  exact fraction_limit (realize hs sing) (wall_nn C hs) ord (anchor_reg R C)
    (terminal_reg R C) (simplex_compact C hs.le) (simplex_nonempty C hs.le)
    (fun _ hz => flow_exists R C hs hz)

theorem physical_load (hs : 0 < S) (sing : ∀ i, (C i).pair = false → R.q i = 1)
    (small : ∀ i, (C i).pair = true →
      (C i).c₂ * S < R.q i * (C i).c₁ * ((C i).J + S)) :
    Limits R C S := by
  apply transfer hs sing
  exact load_limit (realize hs sing) hs small (anchor_reg R C) (terminal_reg R C)
    (simplex_compact C hs.le) (simplex_nonempty C hs.le) (fun _ hz => flow_exists R C hs hz)
end
end CyclicDualPhos.Q5.Physical
