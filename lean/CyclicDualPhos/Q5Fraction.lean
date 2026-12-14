module
public import CyclicDualPhos.Q5FractionModel
public import CyclicDualPhos.Q5Limit

/-! Dissipation with separate stationary weights on the two sites. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Fraction
open Set Filter Topology

variable {ι : Type} [Fintype ι] {R : Routing ι} {L : ι → Law}
  {C : ι → Chemistry} {S m : ℝ} {K : Set (State ι)}

theorem local_order {P : Chemistry} {l : Law} {p q x y : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (site : SiteLaw P l p q x y m) (order : P.pair = true → P.c₂ ≤ q * P.c₁) :
    l.Ordered x y m := by
  obtain ⟨hx,hy,h⟩ := site
  split at h
  · rename_i pair
    obtain ⟨eq,xx,hm,E,kin⟩ := h
    refine Or.inr ⟨eq,hx,xx,hy,E,P.T,P.K,P.J,P.c₁/p,P.c₂/(q*p),P.ht,P.hk,P.hj,
      div_pos P.second (mul_pos hq hp),?_,hm,kin⟩
    rw [div_le_div_iff₀ (mul_pos hq hp) hp]
    linarith only [mul_le_mul_of_nonneg_right (order pair) hp.le]
  · exact Or.inl h.2.2.1

def physicalPool (R : Routing ι) (C : ι → Chemistry) (i : ι) : Pool :=
  ⟨(C i).T, R.p i / (C i).c₁, if (C i).pair then R.retained i / (C i).c₂ else 0,
    (C i).K,(C i).J,(C i).ht,div_pos (R.hp i) (C i).first,
    by split
       · exact (div_pos (mul_pos (R.hq i) (R.hp i)) (C i).second).le
       · exact le_rfl,
    (C i).hk,(C i).hj⟩

theorem recover {x e J : ℝ} (he : 0 < e) (hj : 0 < J) :
    x = bound J x e * (1 + J / e) := by
  unfold bound
  field_simp
  ring

theorem inverse_law (real : Realized R L C S m K) (z : State ι) (hz : z ∈ K) :
    Compatible L (physicalPool R C) S z := by
  obtain ⟨tot,sites⟩ := real z hz
  refine ⟨tot,fun i => ?_⟩
  obtain ⟨hx,hy,h⟩ := sites i
  have p := R.hp i
  have q := R.hq i
  have c := (C i).first
  have d := (C i).second
  have k := (C i).hk
  have j := (C i).hj
  generalize ex : (z i).1 = x at *
  generalize ey : (z i).2 = y at *
  have point : z i = (x,y) := Prod.ext ex ey
  dsimp only [firstFlux,lastFlux]
  rw [ex,ey]
  split at h
  · rename_i pair
    obtain ⟨_,_,_,E,hE⟩ := h
    obtain ⟨he,_,_,hl,_⟩ := hE x (by simp)
    obtain ⟨total,f,g⟩ := hl.self_of_nhds
    have h1 : (physicalPool R C i).a * (L i).F.f x y = bound (C i).K x (E x y) := by
      rw [f]
      dsimp [physicalPool]
      field_simp
    have h2 : (physicalPool R C i).b * (L i).g x y = bound (C i).J y (E x y) := by
      rw [g]
      simp only [physicalPool, pair, ite_true, Routing.retained]
      field_simp
    have ef : (physicalPool R C i).free ((L i).F.f x y) ((L i).g x y) = E x y := by
      rw [Pool.free,h1,h2]
      change (C i).T - _ = _
      linarith only [total]
    refine ⟨?_,?_,ef.symm ▸ he,?_⟩
    · rw [f]; unfold bound; positivity
    · rw [g]; unfold bound; positivity
    rw [Pool.state,ef,h1,h2,point]
    exact Prod.ext (recover he k) (recover he j)
  · rename_i sing
    obtain ⟨_,yz,eq,e,he,total,f⟩ := h
    have h1 : (physicalPool R C i).a * (L i).F.f x y = bound (C i).K x e := by
      rw [f]
      dsimp [physicalPool]
      field_simp
    have h2 : (physicalPool R C i).b = 0 := by simp [physicalPool,sing]
    have ef : (physicalPool R C i).free ((L i).F.f x y) ((L i).g x y) = e := by
      rw [Pool.free,h1,h2,zero_mul,add_zero]
      change (C i).T - _ = _
      linarith only [total]
    have nn : 0 ≤ (L i).F.f x y := by rw [f]; unfold bound; positivity
    refine ⟨nn,eq ▸ nn,ef.symm ▸ he,?_⟩
    rw [Pool.state,ef,h1,h2,zero_mul,zero_mul,point]
    exact Prod.ext (recover he k) yz

theorem accounting (R : Routing ι) (r o I : ι → ℝ) :
    (∑ i, (r i * (R.input r o i - R.p i * r i) +
      ((r i + o i)/2 - I i) * (R.retained i * (r i - o i)))) =
    -(edges R.A r r / 2 + edges R.B r o / 2) -
      ∑ i, R.retained i * ((r i - o i) * I i) := by
  let sent := fun i j => R.A i j * (r j)^2 + R.B i j * (o j)^2
  have cols : (∑ i, ∑ j, sent i j) =
      ∑ j, ((1-R.q j) * R.p j * (r j)^2 + R.retained j * (o j)^2) := by
    rw [Finset.sum_comm]
    simp only [sent, Finset.sum_add_distrib, ← Finset.sum_mul, R.split, R.term, Routing.retained]
  have rows : edges R.A r r + edges R.B r o =
      (∑ i, (R.p i * (r i)^2 - 2*r i * R.input r o i)) + ∑ i, ∑ j, sent i j := by
    unfold edges
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← R.row i, Routing.input, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold sent
    ring
  rw [← add_div,rows,cols,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Routing.retained
  ring

theorem cost_nn (R : Routing ι) (L : ι → Law) (hm : 0 ≤ m) (z : State ι) :
    0 ≤ cost R L m z := by
  have h (M : ι → ι → ℝ) (nn : ∀ i j, 0 ≤ M i j) (r o : ι → ℝ) : 0 ≤ edges M r o :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (nn i j) (sq_nonneg _)
  exact add_nonneg (add_nonneg (div_nonneg (h _ R.ha _ _) (by norm_num))
    (div_nonneg (h _ R.hb _ _) (by norm_num)))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_pos (R.hq i) (R.hp i)).le (sq_nonneg _)))

theorem cost_zero (R : Routing ι) (L : ι → Law) (hm : 0 ≤ m) (z : State ι) :
    cost R L m z = 0 ↔ common L z := by
  let r := firstFlux L z
  let o := lastFlux L z
  have ha (i j : ι) : 0 ≤ R.A i j * (r i - r j)^2 := mul_nonneg (R.ha i j) (sq_nonneg _)
  have hb (i j : ι) : 0 ≤ R.B i j * (r i - o j)^2 := mul_nonneg (R.hb i j) (sq_nonneg _)
  have hh (i : ι) : 0 < R.retained i := mul_pos (R.hq i) (R.hp i)
  have hi (i : ι) : 0 ≤ R.retained i * (r i - o i)^2 := mul_nonneg (hh i).le (sq_nonneg _)
  have A : 0 ≤ edges R.A r r :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j
  have B : 0 ≤ edges R.B r o :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j
  have H : 0 ≤ inside R.retained r o := Finset.sum_nonneg fun i _ => hi i
  have g : 0 < 1 / (2 * (1 + 2*m)) := by positivity
  change edges R.A r r / 2 + edges R.B r o / 2 +
    1 / (2 * (1 + 2*m)) * inside R.retained r o = 0 ↔ ∀ i j, r i = o j
  constructor
  · intro h
    have hz : inside R.retained r o = 0 :=
      (mul_eq_zero.mp (show 1/(2*(1+2*m)) * inside R.retained r o = 0 from
        by linarith [mul_nonneg g.le H])).resolve_left g.ne'
    rw [hz,mul_zero] at h
    have e (j : ι) : r j = o j := by
      have d := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hi k)).mp hz j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp d).resolve_left (hh j).ne'))
    have link (j i : ι) (hij : 0 < R.A i j + R.B i j) : r i = o j := by
      have za : edges R.A r r = 0 := by linarith
      have zb : edges R.B r o = 0 := by linarith
      have az := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => ha k l)).mp za i (Finset.mem_univ i)
      have bz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => hb k l)).mp zb i (Finset.mem_univ i)
      have aa := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha i k)).mp az j (Finset.mem_univ j)
      have bb := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hb i k)).mp bz j (Finset.mem_univ j)
      rw [e j] at aa
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
        (show (R.A i j + R.B i j) * (r i - o j)^2 = 0 by rw [add_mul,aa,bb,add_zero])).resolve_left
          hij.ne'))
    intro i j
    induction R.paths j i with
    | refl => exact e j
    | @tail b c _ bc ih => exact (link b c bc).trans ((e b).symm.trans ih)
  · intro eq
    have same : r = o := funext fun i => eq i i
    have all (i j : ι) : o i = o j := (eq i i).symm.trans (eq i j)
    have zero (M : ι → ι → ℝ) : edges M o o = 0 := Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => by simp [all i j]
    rw [same,zero,zero]
    simp [inside]


theorem continuous_cost (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2)) :
    Continuous (cost R L m) := by
  have r (i : ι) : Continuous (fun z => firstFlux L z i) := (L i).F.cf.comp (continuous_apply i)
  have o (i : ι) : Continuous (fun z => lastFlux L z i) := (cg i).comp (continuous_apply i)
  exact ((Continuous.div_const (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (((r i).sub (r j)).pow 2)) 2).add
    (Continuous.div_const (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (((r i).sub (o j)).pow 2)) 2)).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((r i).sub (o i)).pow 2)))

def SiteLoss (L : ι → Law) (K : Set (State ι)) (m : ℝ) : Prop :=
  ∀ z ∈ K, ∀ i, let h := firstFlux L z i - lastFlux L z i
               1 / (2 * (1 + 2 * m)) * h^2 ≤ h * (L i).corr (z i).1 (z i).2

theorem from_loss (losses : SiteLoss L K m) (hm : 0 ≤ m)
    (cb : ∀ i, Continuous ((L i).B 0))
    {f : ℝ → State ι} (flow : Flow R L K f) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    DifferentiableAt ℝ (value L ∘ f) t ∧
    deriv (value L ∘ f) t ≤ -cost R L m (f t) ∧
    (cost R L m (f t) = 0 ↔ common L (f t)) := by
  obtain ⟨u,v,hu,hv,hx,hy,ode⟩ := flow.smooth
  let r := firstFlux L (f t)
  let o := lastFlux L (f t)
  let I := fun i => (L i).corr (f t i).1 (f t i).2
  let γ := 1 / (2 * (1 + 2*m))
  have loss (i : ι) : γ * (r i - o i)^2 ≤ (r i - o i) * I i :=
    losses _ (flow.stays t ht) i
  have hd : HasDerivAt (value L ∘ f) (-(edges R.A r r / 2 + edges R.B r o / 2) -
      ∑ i, R.retained i * ((r i - o i) * I i)) t := by
    rw [← accounting]
    change HasDerivAt (fun a => ∑ i, (L i).W (f a i).1 (f a i).2) _ _
    apply HasDerivAt.fun_sum
    intro i _
    apply (potential_deriv (L i).F (L i).B (fun a => (f a i).1) (fun a => (f a i).2)
      (u i) (v i) t (hu i) (hv i) (hx i) (hy i) (cb i)
      (fun z _ => (L i).compatible _ _)).congr_deriv
    rw [(ode t ht i).1, (ode t ht i).2]
    rfl
  refine ⟨hd.differentiableAt,?_,cost_zero R L hm _⟩
  rw [hd.deriv]
  change _ ≤ -(edges R.A r r / 2 + edges R.B r o / 2 + γ * inside R.retained r o)
  rw [neg_add _ (γ * inside R.retained r o), ← sub_eq_add_neg,inside,Finset.mul_sum]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (loss i) (mul_pos (R.hq i) (R.hp i)).le

theorem from_site_loss [Nonempty ι] (real : Realized R L C S m K)
    {n : ℝ} (hn : 0 ≤ n) (losses : SiteLoss L K n)
    (cb : ∀ i, Continuous ((L i).B 0))
    (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2))
    (kc : IsCompact K) (ne : K.Nonempty)
    (start : ∀ z ∈ K, ∃ f, Flow R L K f ∧ f 0 = z) :
    ∃ z ∈ K, common L z ∧ (∀ b ∈ K, common L b → b = z) ∧
      ∀ f, Flow R L K f → Tendsto f atTop (𝓝 z) := by
  have hd {f} (hf : Flow R L K f) : Descent K (value L) (cost R L n) f := by
    intro t ht
    have dec := from_loss losses hn cb hf ht
    exact ⟨hf.stays t ht,dec.1,dec.2.1⟩
  have init : ∀ z ∈ K, ∃ f, Descent K (value L) (cost R L n) f ∧ f 0 = z := by
    intro z hz
    obtain ⟨f,hf,e⟩ := start z hz
    exact ⟨f,hd hf,e⟩
  have nn (z : State ι) (_ : z ∈ K) := cost_nn R L hn z
  have uniq (z) (hz : z ∈ K) (b) (hb : b ∈ K) :=
    single_state (physicalPool R C) S (inverse_law real z hz) (inverse_law real b hb)
  have cv := (continuous_value cb).continuousOn (s := K)
  obtain ⟨z,hz,mi⟩ := kc.exists_isMinOn ne cv
  have mz := minimum_zero nn init hz mi
  have cz := (cost_zero R L hn z).mp mz
  refine ⟨z,hz,cz,fun b hb cb' => uniq b hb z hz cb' cz,fun f hf => ?_⟩
  exact compact_limit kc cv (continuous_cost cg).continuousOn nn init
    (fun a h1 b h2 e1 e2 => uniq a h1 b h2 ((cost_zero R L hn a).mp e1)
      ((cost_zero R L hn b).mp e2)) hz mz (hd hf)

theorem ordered_losses (real : Realized R L C S m K) (ord : Ordered R C) :
    SiteLoss L K m :=
  fun z hz i => (L i).loss (local_order (R.hp i) (R.hq i) ((real z hz).2 i) (ord i)).valid

theorem fraction_descent (real : Realized R L C S m K) (hm : 0 ≤ m)
    (ord : Ordered R C) (cb : ∀ i, Continuous ((L i).B 0))
    {f : ℝ → State ι} (flow : Flow R L K f) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    DifferentiableAt ℝ (value L ∘ f) t ∧
    deriv (value L ∘ f) t ≤ -cost R L m (f t) ∧
    (cost R L m (f t) = 0 ↔ common L (f t)) := by
  exact from_loss (ordered_losses real ord) hm cb flow ht

theorem fraction_limit [Nonempty ι] (real : Realized R L C S m K) (hm : 0 ≤ m)
    (ord : Ordered R C) (cb : ∀ i, Continuous ((L i).B 0))
    (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2))
    (kc : IsCompact K) (ne : K.Nonempty)
    (start : ∀ z ∈ K, ∃ f, Flow R L K f ∧ f 0 = z) :
    ∃ z ∈ K, common L z ∧ (∀ b ∈ K, common L b → b = z) ∧
      ∀ f, Flow R L K f → Tendsto f atTop (𝓝 z) := by
  exact from_site_loss real hm (ordered_losses real ord) cb cg kc ne start
end CyclicDualPhos.Q5.Fraction
