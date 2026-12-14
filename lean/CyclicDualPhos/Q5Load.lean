module
public import CyclicDualPhos.Q5Fraction

/-! A fixed-total certificate even when order alone gives no guarantee. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q5.Fraction
open Set Filter Topology MeasureTheory
open scoped Interval
variable {ι : Type} [Fintype ι] {R : Routing ι} {L : ι → Law}
  {C : ι → Chemistry} {S m : ℝ} {K : Set (State ι)}

/-- The adverse slope t is bounded by S/J. It suffices to compare at this endpoint. -/
theorem slope_at_load {a b u v s t k J n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 0 < k) (hj : 0 < J) (hn : 0 ≤ n)
    (hS : 0 < S) (cap : t ≤ S / J)
    (margin : (1 + n) * b * S ≤ n * a * (J + S)) :
    let fx := k * a * u * (1+t)
    let gx := -(k * b * u * t)
    let fy := -(k * a * s * v)
    0 < fx - gx ∧ (fx - gx) / (2 * (1+2*n)) ≤ (fx+gx)/2 - fy := by
  have he := (le_div_iff₀ hj).mp cap
  have hbound : (1+n)*b*t ≤ n*a*(1+t) := by
    apply le_of_mul_le_mul_right _ hS
    linarith only [mul_le_mul_of_nonneg_right margin ht,
      mul_le_mul_of_nonneg_left he (show 0 ≤ n*a by positivity)]
  dsimp
  constructor
  · rw [sub_neg_eq_add]
    positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(1+2*n))).2
    linarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ k*u by positivity),
      show 0 ≤ k*a*s*v*(1+2*n) by positivity]

theorem load_loss {P : Chemistry} {l : Law} {x y p q n : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hn : 0 ≤ n) (hS : 0 < S)
    (site : SiteLaw P l p q x y m) (small : y ≤ S)
    (margin : P.pair = true → (1 + n) * P.c₂ * S ≤ n * q * P.c₁ * (P.J + S)) :
    (1 / (2*(1+2*n))) * (l.F.f x y - l.g x y)^2 ≤
      (l.F.f x y - l.g x y) * l.corr x y := by
  obtain ⟨hx,hy,h⟩ := site
  split at h
  · rename_i pair
    obtain ⟨base,hX,_,E,data⟩ := h
    let D := fun z => l.F.fx z y - l.gx z y
    have der (z : ℝ) (_ : z ∈ [[l.X y, x]]) :
        HasDerivAt (fun w => l.F.f w y - l.g w y) (D z) z :=
      (l.dfx z y).fun_sub (l.dg z y)
    have dc : Continuous D :=
      (l.F.cx.comp (continuous_id.prodMk continuous_const)).sub (l.cg y)
    have slope (z : ℝ) (hz : z ∈ [[l.X y, x]]) :
        0 < D z ∧ 1/(2*(1+2*n)) * D z ≤ l.A z y := by
      obtain ⟨u,v,s,t,k,hu,hv,hs,ht,cap,hk,e1,e2,e3⟩ :=
        kinetic_slope l E P.hk P.hj ((le_min hX hx).trans hz.1) hy
          (div_le_div_of_nonneg_right small P.hj.le) (data z hz)
      unfold D Law.A
      rw [one_div, ← div_eq_inv_mul,e1,e2,e3]
      apply slope_at_load (div_pos P.first hp) (div_pos P.second (mul_pos hq hp))
        hu hv hs ht hk P.hj hn hS cap
      field_simp
      linarith only [margin pair]
    exact integral_loss (H := fun z => l.F.f z y - l.g z y) (X := l.X y) (x := x)
      (A := fun z => l.A z y) (sub_eq_zero.mpr base) der (dc.intervalIntegrable _ _)
      ((l.ca y).intervalIntegrable _ _) (fun z hz => (slope z hz).1.le) (fun z hz => (slope z hz).2)
  · simp [h.2.2.1]

theorem load_limit [Nonempty ι] (real : Realized R L C S m K) (hs : 0 < S)
    (small : ∀ i, (C i).pair = true →
      (C i).c₂ * S < R.q i * (C i).c₁ * ((C i).J + S))
    (cb : ∀ i, Continuous ((L i).B 0))
    (cg : ∀ i, Continuous (fun z : ℝ × ℝ => (L i).g z.1 z.2))
    (kc : IsCompact K) (ne : K.Nonempty)
    (start : ∀ z ∈ K, ∃ f, Flow R L K f ∧ f 0 = z) :
    ∃ z ∈ K, common L z ∧ (∀ b ∈ K, common L b → b = z) ∧
      ∀ f, Flow R L K f → Tendsto f atTop (𝓝 z) := by
  let gap := fun i => R.q i * (C i).c₁ * ((C i).J + S) - (C i).c₂ * S
  let ratio := fun i => (C i).c₂ * S / gap i
  let n := ∑ i, max 0 (ratio i)
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => le_max_left _ _
  apply from_site_loss real hn _ cb cg kc ne start
  intro z hz i
  have total := (real z hz).1
  have law := (real z hz).2
  have yh : (z i).2 ≤ S := by
    rw [← total]
    apply (le_add_of_nonneg_left (law i).1).trans
    exact Finset.single_le_sum (f := fun j => (z j).1 + (z j).2)
      (fun j _ => add_nonneg (law j).1 (law j).2.1) (Finset.mem_univ i)
  apply load_loss (R.hp i) (R.hq i) hn hs (law i) yh
  intro pair
  have lo : ratio i ≤ n := (le_max_right _ _).trans
    (Finset.single_le_sum (f := fun j => max 0 (ratio j))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  have g : 0 < gap i := sub_pos.mpr (small i pair)
  have h := (div_le_iff₀ g).mp lo
  unfold gap at h
  linarith only [h]

end CyclicDualPhos.Q5.Fraction
