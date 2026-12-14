module
public import CyclicDualPhos.Q7Expand
/-! Fixed chemistry, both loads fixed before the positive pool multiplier. -/
@[expose] public section
namespace CyclicDualPhos.Q5.Physical
open Filter Topology Fraction

theorem scarce_switch {q d : ℝ} (hq : 0 < q) (hu : q ≤ 1) (bad : q < d) :
    ∃ (n : ℕ) (G : Graph (Fin n)) (C : Fin n → Chemistry) (low high ε : ℝ),
      (n = 2 ∨ n = 4) ∧ 0 < low ∧ low < high ∧ 0 < ε ∧
      (∃ i j, i ≠ j ∧ C i = C j ∧ ∀ k, (C k).pair = true ↔ k = i ∨ k = j) ∧
      (∀ i, (C i).pair = true → G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d) ∧
      (∀ i, (C i).pair = false → G.q i = 1) ∧
      ∀ e : ℝ, ∀ he : 0 < e, e < ε →
        G.limits (scalePools C e he) low ∧
        G.expands (scalePools C e he) high ∧
        (∃! z, G.steady (scalePools C e he) high z) ∧
        ∃ f, G.sol (scalePools C e he) high f ∧ ∀ w, ¬ Tendsto f atTop (𝓝 w) := by
  have hd := hq.trans bad
  obtain ⟨p,hn⟩ := Scarce.choose_params hq bad
  obtain ⟨ε,hε,stay⟩ := p.fixed hu hd hn
  let high := p.mass 1 0
  let low := min (high/2) ((q/d)/2)
  have hp : 0 < high := p.mass0 hu
  have lpos : 0 < low := lt_min (half_pos hp) (half_pos (div_pos hq hd))
  have lh : low < high := (min_le_left _ _).trans_lt (half_lt_self hp)
  have dl : d * low < q := by
    rw [mul_comm]
    apply (lt_div_iff₀ hd).mp
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos hq hd))
  have small {n : ℕ} [Nonempty (Fin n)] (G : Graph (Fin n)) (C : Fin n → Chemistry)
      (sing : ∀ i, (C i).pair = false → G.q i = 1)
      (pairs : ∀ i, (C i).pair = true →
        G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d ∧ (C i).J = 1)
      (e : ℝ) (he : 0 < e) : G.limits (scalePools C e he) low := by
    apply graph_limits G (scalePools C e he) lpos sing
    intro i h
    right
    obtain ⟨a,b,c,j⟩ := pairs i h
    change (C i).c₂ * low < G.q i * (C i).c₁ * ((C i).J + low)
    rw [a,b,c,j]
    linarith [mul_pos hq lpos]
  rcases hu.eq_or_lt with eq|lt
  · subst q
    let C := p.kin2 hd
    have si (i) (_ : (C i).pair = false) : two.q i = 1 := rfl
    refine ⟨2,two,C,low,high,ε,Or.inl rfl,lpos,lh,hε,⟨0,1,by decide,rfl,?_⟩,
      fun _ _ => ⟨rfl,rfl,rfl⟩,si,?_⟩
    · intro i; fin_cases i <;> simp [C,Scarce.Params.kin2,Scarce.Params.pair]
    intro e he hlt
    obtain ⟨r,hr,ru,hm,neg⟩ := stay e he hlt
    have grow : two.expands (scalePools C e he) high := by
      unfold high
      rw [← hm]
      exact p.expand2 hd he hr ru neg
    exact ⟨small two C si (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩) e he,grow,no_limit hp si grow⟩
  · have hh : 0 < p.H := mul_pos (sub_pos.mpr lt) p.jp
    let C := p.kin4 hd hh
    let G := four q hq lt
    have si (i) : (C i).pair = false → G.q i = 1 := by
      fin_cases i <;> simp [C,G,four,Scarce.Params.kin4,Scarce.Params.pair,Scarce.Params.helper]
    have ty (i) : (C i).pair = true →
        G.q i = q ∧ (C i).c₁ = 1 ∧ (C i).c₂ = d ∧ (C i).J = 1 := by
      fin_cases i <;> simp [C,G,four,Scarce.Params.kin4,Scarce.Params.pair,Scarce.Params.helper]
    refine ⟨4,G,C,low,high,ε,Or.inr rfl,lpos,lh,hε,⟨0,1,by decide,rfl,?_⟩,
      fun i h => ⟨(ty i h).1,(ty i h).2.1,(ty i h).2.2.1⟩,si,?_⟩
    · intro i; fin_cases i <;> simp [C,Scarce.Params.kin4,Scarce.Params.pair,Scarce.Params.helper]
    intro e he hlt
    obtain ⟨r,hr,ru,hm,neg⟩ := stay e he hlt
    have grow : G.expands (scalePools C e he) high := by
      unfold high
      rw [← hm]
      exact p.expand4 hq lt hd hh he hr ru neg
    exact ⟨small G C si ty e he,grow,no_limit hp si grow⟩

end CyclicDualPhos.Q5.Physical
